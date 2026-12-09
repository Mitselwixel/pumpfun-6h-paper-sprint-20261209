// Pump.fun 6H paper sprint bot (agent-fun/replay/v2).
//
// Strategy: sustained-inflow momentum with hard, fee-aware exits.
// A coin becomes a candidate the first time its real SOL reserve crosses a
// threshold while cumulative buy inflow dominates sell outflow and several
// distinct buyers have participated. Ticket size scales with the reserve
// (and never exceeds the harness order cap), so early entries are small and
// proven curves get a larger stake. Positions are cut on a stop-loss, a
// trailing stop once they have run, stagnation, or a maximum hold time.
// One add-on buy is allowed into a position that is already well in profit
// on a curve whose reserve has at least doubled since entry.
//
// Deterministic: no clock, no randomness, no environment reads. Time comes
// only from event timestamps in each batch; ties break on the mint string.

import { createInterface } from "node:readline";

const SOL = 1_000_000_000;

// Entry rules.
const TRIGGER_RESERVE_SOL = 5; // launch reserve that makes a coin a candidate
const LATE_TRIGGER_RESERVE_SOL = 1.2; // guardrail fallback late in the window
const MAX_RESERVE_SOL = 65; // too close to completion: little upside left
const MAX_ENTRY_RESERVE_SOL = 15; // beyond this the launch burst already happened
const MAX_COIN_AGE_SEC = 30; // snipe the launch, never chase a pumped curve
const MAX_ENTRY_TRADES = 2; // only the first few trades of a curve
const MIN_TRADES = 1;
const MIN_DISTINCT_BUYERS = 1;
const MIN_BUY_SELL_RATIO = 3;
const MAX_CREATOR_BUY_SHARE = 1; // the first buy is often the creator's own
const CANDIDATE_TTL_SEC = 10; // a crossed coin stays buyable this long
const MIN_PRICE_VS_PEAK = 0.97; // never buy a coin already retracing from its peak
const ENTRY_COOLDOWN_SEC = 180; // pace new entries; bursts are adversely selected
const MAX_TICKET_SOL = 0.03;
const MIN_TICKET_SOL = 0.0105;
const CAP_FRACTION = 0.92; // stay safely under the per-batch order cap
const MAX_DEPLOYED_SOL = 0.8; // total cost basis cap: drawdown stays tiny
const BUY_SLIPPAGE_BPS = 800;

// Exit rules (multiples of the blended entry price, fees included in cost).
const STOP_LOSS = 0.85;
const TRAIL_ARM = 1.15; // trailing stop arms after this gain
const TRAIL_GIVEBACK = 0.88; // exit if price falls to this share of the peak
const STAGNATION_SEC = 240;
const STAGNATION_GAIN = 1.05;
const MAX_HOLD_SEC = 1800;
const SELL_SLIPPAGE_BPS = 1500;

// Add-on rules.
const ADDON_GAIN = 1.5;
const ADDON_RESERVE_MULTIPLE = 2;
const MAX_ADDON_SOL = 0.05;

// Guardrail fallback: need round trips on at least 20 coins.
const GUARDRAIL_TARGET = 24;
const GUARDRAIL_FALLBACK_AFTER_SEC = 3.5 * 3600;

interface CurveStats {
  createdAt: number | null;
  firstSeenAt: number;
  lastSeenAt: number;
  trades: number;
  buySol: number;
  sellSol: number;
  creator: string | null;
  creatorBuySol: number;
  buyers: Set<string>;
  price: number; // lamports per token unit
  realReserveSol: number;
  complete: boolean;
  crossedAt: number | null;
  peakPrice: number;
}

interface HeldInfo {
  entryAt: number;
  entryReserveSol: number;
  peakPrice: number;
  added: boolean;
}

interface PendingOrder {
  side: string;
  mint: string;
  quoteSol: number;
}

let caps = { max_open_positions: 5, max_order_bps_of_real_reserve: 100, max_orders_per_batch: 16 };
let txFeeSol = 0.000105;
let cashSol = 10;
let nowSec = 0;
let startSec: number | null = null;
let nextClientId = 1;
let completedRoundTrips = 0;
let lastEntryAt = -1_000_000;

const curves = new Map<string, CurveStats>();
const positions = new Map<string, { tokens: bigint; costSol: number }>();
const held = new Map<string, HeldInfo>();
const pending = new Map<string, PendingOrder>();
const tradedMints = new Set<string>();

function curveFor(mint: string): CurveStats {
  let c = curves.get(mint);
  if (!c) {
    c = {
      createdAt: null,
      firstSeenAt: nowSec,
      lastSeenAt: nowSec,
      trades: 0,
      buySol: 0,
      sellSol: 0,
      creator: null,
      creatorBuySol: 0,
      buyers: new Set<string>(),
      price: 0,
      realReserveSol: 0,
      complete: false,
      crossedAt: null,
      peakPrice: 0,
    };
    curves.set(mint, c);
  }
  return c;
}

function applyReserves(c: CurveStats, virtualQuote: string, virtualToken: string, realQuote: string): void {
  const vq = Number(virtualQuote);
  const vt = Number(virtualToken);
  if (vt > 0) c.price = vq / vt;
  if (c.price > c.peakPrice) c.peakPrice = c.price;
  c.realReserveSol = Number(realQuote) / SOL;
}

function triggerReserveSol(): number {
  if (
    startSec !== null &&
    nowSec - startSec > GUARDRAIL_FALLBACK_AFTER_SEC &&
    completedRoundTrips < GUARDRAIL_TARGET
  ) {
    return LATE_TRIGGER_RESERVE_SOL;
  }
  return TRIGGER_RESERVE_SOL;
}

function maybeCross(c: CurveStats): void {
  if (c.crossedAt === null && c.realReserveSol >= triggerReserveSol()) {
    c.crossedAt = nowSec;
  }
}

function pendingBuyMints(): Set<string> {
  const mints = new Set<string>();
  for (const p of pending.values()) if (p.side === "buy") mints.add(p.mint);
  return mints;
}

function pendingSellMints(): Set<string> {
  const mints = new Set<string>();
  for (const p of pending.values()) if (p.side === "sell") mints.add(p.mint);
  return mints;
}

function deployedSol(): number {
  let total = 0;
  for (const pos of positions.values()) total += pos.costSol;
  for (const p of pending.values()) if (p.side === "buy") total += p.quoteSol;
  return total;
}

function freeCashSol(): number {
  let free = cashSol;
  for (const p of pending.values()) {
    free -= txFeeSol;
    if (p.side === "buy") free -= p.quoteSol;
  }
  return free;
}

function orderCapSol(c: CurveStats): number {
  return (c.realReserveSol * caps.max_order_bps_of_real_reserve) / 10000;
}

function decideOrders(): unknown[] {
  const orders: unknown[] = [];
  const sellPending = pendingSellMints();
  const buyPending = pendingBuyMints();
  let free = freeCashSol();
  let deployed = deployedSol();

  // Exits first: freeing a slot matters more than opening a new position.
  for (const [mint, pos] of positions) {
    if (orders.length >= caps.max_orders_per_batch) break;
    if (sellPending.has(mint)) continue;
    const c = curves.get(mint);
    const info = held.get(mint);
    if (!c || !info || c.price <= 0 || pos.tokens <= 0n) continue;
    if (c.price > info.peakPrice) info.peakPrice = c.price;
    const entryPrice = (pos.costSol * SOL) / Number(pos.tokens);
    if (entryPrice <= 0) continue;
    const gain = c.price / entryPrice;
    const age = nowSec - info.entryAt;
    const stopLoss = gain <= STOP_LOSS;
    const trailing = info.peakPrice >= entryPrice * TRAIL_ARM && c.price <= info.peakPrice * TRAIL_GIVEBACK;
    const stagnant = age >= STAGNATION_SEC && gain < STAGNATION_GAIN;
    const tooOld = age >= MAX_HOLD_SEC;
    if (stopLoss || trailing || stagnant || tooOld || c.complete) {
      orders.push({
        side: "sell",
        client_id: "o" + nextClientId++,
        mint,
        token_amount: pos.tokens.toString(),
        max_slippage_bps: SELL_SLIPPAGE_BPS,
      });
      sellPending.add(mint);
    }
  }

  // Add-on into a proven winner whose curve kept growing.
  for (const [mint, pos] of positions) {
    if (orders.length >= caps.max_orders_per_batch) break;
    if (sellPending.has(mint) || buyPending.has(mint)) continue;
    const c = curves.get(mint);
    const info = held.get(mint);
    if (!c || !info || info.added || c.complete || c.price <= 0) continue;
    const entryPrice = (pos.costSol * SOL) / Number(pos.tokens);
    if (entryPrice <= 0 || c.price / entryPrice < ADDON_GAIN) continue;
    if (c.realReserveSol < info.entryReserveSol * ADDON_RESERVE_MULTIPLE) continue;
    if (c.realReserveSol > MAX_RESERVE_SOL) continue;
    const amount = Math.min(MAX_ADDON_SOL, orderCapSol(c) * CAP_FRACTION);
    if (amount < MIN_TICKET_SOL) continue;
    if (free < amount + txFeeSol || deployed + amount > MAX_DEPLOYED_SOL) continue;
    orders.push({
      side: "buy",
      client_id: "o" + nextClientId++,
      mint,
      quote_lamports: String(Math.floor(amount * SOL)),
      max_slippage_bps: BUY_SLIPPAGE_BPS,
    });
    info.added = true;
    buyPending.add(mint);
    free -= amount + txFeeSol;
    deployed += amount;
  }

  // New entries, strongest reserve first; mint string breaks ties.
  const committed = new Set<string>([...positions.keys(), ...buyPending]);
  let slots = caps.max_open_positions - committed.size;
  if (slots > 0) {
    const trigger = triggerReserveSol();
    const candidates: Array<{ mint: string; c: CurveStats }> = [];
    for (const [mint, c] of curves) {
      if (tradedMints.has(mint) || committed.has(mint) || c.complete) continue;
      if (c.crossedAt === null || nowSec - c.crossedAt > CANDIDATE_TTL_SEC) continue;
      if (c.realReserveSol < trigger * 0.9 || c.realReserveSol > MAX_ENTRY_RESERVE_SOL) continue;
      if (c.peakPrice <= 0 || c.price < c.peakPrice * MIN_PRICE_VS_PEAK) continue;
      if (c.trades < MIN_TRADES || c.trades > MAX_ENTRY_TRADES) continue;
      if (c.buyers.size < MIN_DISTINCT_BUYERS) continue;
      if (c.buySol < MIN_BUY_SELL_RATIO * Math.max(c.sellSol, 0.01)) continue;
      if (c.creatorBuySol > MAX_CREATOR_BUY_SHARE * Math.max(c.buySol, 0.01)) continue;
      if (c.createdAt !== null && nowSec - c.createdAt > MAX_COIN_AGE_SEC) continue;
      candidates.push({ mint, c });
    }
    candidates.sort((a, b) => {
      if (b.c.realReserveSol !== a.c.realReserveSol) return b.c.realReserveSol - a.c.realReserveSol;
      return a.mint < b.mint ? -1 : 1;
    });
    for (const { mint, c } of candidates) {
      if (slots <= 0 || orders.length >= caps.max_orders_per_batch) break;
      const cooldown = trigger < TRIGGER_RESERVE_SOL ? 60 : ENTRY_COOLDOWN_SEC;
      if (nowSec - lastEntryAt < cooldown) break;
      const amount = Math.min(MAX_TICKET_SOL, orderCapSol(c) * CAP_FRACTION);
      if (amount < MIN_TICKET_SOL) continue;
      if (free < amount + txFeeSol || deployed + amount > MAX_DEPLOYED_SOL) continue;
      orders.push({
        side: "buy",
        client_id: "o" + nextClientId++,
        mint,
        quote_lamports: String(Math.floor(amount * SOL)),
        max_slippage_bps: BUY_SLIPPAGE_BPS,
      });
      tradedMints.add(mint);
      buyPending.add(mint);
      lastEntryAt = nowSec;
      slots -= 1;
      free -= amount + txFeeSol;
      deployed += amount;
    }
  }

  return orders;
}

function applyBatch(batch: any): void {
  // Fills resolve pending orders; a filled sell closes a round trip.
  for (const fill of batch.fills ?? []) {
    const was = pending.get(fill.client_id);
    pending.delete(fill.client_id);
    if (fill.status === "filled" && fill.side === "sell" && was) {
      completedRoundTrips += 1;
    }
    if (fill.status !== "filled" && fill.side === "buy" && was) {
      // A rejected or failed buy never opened the coin: allow a later retry
      // only if it was an add-on the position still qualifies for.
      const info = held.get(fill.mint);
      if (info && positions.has(fill.mint)) info.added = false;
      else tradedMints.delete(fill.mint);
    }
  }

  cashSol = Number(batch.account.cash_lamports) / SOL;
  positions.clear();
  for (const p of batch.account.positions ?? []) {
    const tokens = BigInt(p.token_amount);
    if (tokens > 0n) {
      positions.set(p.mint, { tokens, costSol: Number(p.cost_lamports) / SOL });
    }
  }

  for (const mark of batch.marks ?? []) {
    const c = curveFor(mark.mint);
    applyReserves(c, mark.virtual_quote_reserves, mark.virtual_token_reserves, mark.real_quote_reserves);
    c.lastSeenAt = nowSec;
    maybeCross(c);
  }

  for (const e of batch.events ?? []) {
    const ts = Number(e.timestamp ?? e.block_time ?? 0);
    if (ts > nowSec) nowSec = ts;
    if (startSec === null && nowSec > 0) startSec = nowSec;
    const c = curveFor(e.mint);
    c.lastSeenAt = nowSec;
    if (e.event === "CreateEvent") {
      c.createdAt = ts;
      c.creator = e.creator ?? null;
      applyReserves(c, e.virtual_quote_reserves, e.virtual_token_reserves, "0");
    } else if (e.event === "TradeEvent") {
      if (c.creator === null && e.creator) c.creator = e.creator;
      c.trades += 1;
      const quoteSol = Number(e.quote_amount) / SOL;
      if (e.is_buy) {
        c.buySol += quoteSol;
        if (c.creator !== null && e.user === c.creator) c.creatorBuySol += quoteSol;
        if (c.buyers.size < 64) c.buyers.add(e.user);
      } else {
        c.sellSol += quoteSol;
      }
      applyReserves(c, e.virtual_quote_reserves, e.virtual_token_reserves, e.real_quote_reserves);
      maybeCross(c);
    } else if (e.event === "CompleteEvent") {
      c.complete = true;
    }
  }

  // Track held positions; drop bookkeeping once a position is gone.
  for (const mint of positions.keys()) {
    if (!held.has(mint)) {
      const c = curves.get(mint);
      held.set(mint, {
        entryAt: nowSec,
        entryReserveSol: c ? c.realReserveSol : 0,
        peakPrice: c ? c.price : 0,
        added: false,
      });
    }
  }
  for (const mint of [...held.keys()]) {
    if (!positions.has(mint) && !pendingBuyMints().has(mint)) held.delete(mint);
  }

  // Prune stale curves so a long window stays light; held coins stay.
  if (curves.size > 4000) {
    for (const [mint, c] of curves) {
      if (!positions.has(mint) && nowSec - c.lastSeenAt > 3600) curves.delete(mint);
    }
  }
}

async function main(): Promise<void> {
  const rl = createInterface({ input: process.stdin, crlfDelay: Infinity });
  for await (const line of rl) {
    if (!line.trim()) continue;
    const msg = JSON.parse(line);
    if (msg.type === "hello") {
      caps = msg.caps;
      txFeeSol = (Number(msg.fees.base_fee_lamports) + Number(msg.fees.priority_fee_lamports)) / SOL;
      cashSol = Number(msg.capital.lamports) / SOL;
    } else if (msg.type === "batch") {
      applyBatch(msg);
      const orders = decideOrders();
      for (const o of orders as any[]) {
        pending.set(o.client_id, {
          side: o.side,
          mint: o.mint,
          quoteSol: o.side === "buy" ? Number(o.quote_lamports) / SOL : 0,
        });
      }
      process.stdout.write(JSON.stringify({ type: "reply", seq: msg.seq, orders }) + "\n");
    } else if (msg.type === "done") {
      return;
    }
  }
}

await main();
