# Phase 1 — MultiTrend + Market Trend + STR/TLOC (approximations)

Built 29 Dec 2026 in this copy only. Original `../optionstar-lite/app.py`
untouched, nothing pushed/deployed, no token used, no order logic changed.

**These are NOT OptionStar's proprietary formulas.** They are deterministic
approximations from data the app already has. Values will differ from
OptionStar; validate/tune against screenshots before trusting them.

## What was added (322 lines added, 0 removed; app.py 1263 → 1585 lines)

1. `state["phase1"]` default block (additive; all existing `/api/state`
   fields unchanged, monitor hook fields intact).
2. Pure functions before `evaluate_priority_signals`:
   `_leg_vwap_poc`, `compute_straddle`, `_leg_checks`,
   `compute_multitrend`, `compute_market_trend`, `compute_phase1`.
3. In `refresh_bars_and_signals`: compute `phase1` after existing
   sig/pnl and store into state. Display/state only — **not** used by
   entry/exit/order logic, risk limits, or auth (separate jobs).
4. UI panel under the KPI grid: MultiTrend label, CE/PE dots + G/R counts,
   Market Trend + confidence %, STR/TLOC/trend/raise flag, vote breakdown.
   Updated in existing `poll()`.

## Formulas

### STR / Straddle / TLOC (`compute_straddle`)
- `straddle_t = CE close + PE close` (selected strike, 1-min bars)
- Straddle VWAP = Σ(typical_straddle × (CE vol + PE vol)) / Σ(CE vol + PE vol),
  typical = (H+L+C)/3 per leg. Volume-weighted; missing volumes degrade to
  typical-price average.
- **TLOC = straddle VWAP**; bands = TLOC ± 1.0 × stdev(straddle − running
  VWAP) over session (min width 0.5).
- Trend: RISING if value > TLOC and 5-bar slope > +0.2%; FALLING if
  value < TLOC and slope < −0.2%; else FLAT.
- Raise flag from last 5 bars' leg contributions: straddle up + PE drove it
  → `PUT RAISE`; CE drove it → `CALL RAISE`; straddle down → `DECAY`.

### MultiTrend (`compute_multitrend`, `_leg_checks`)
Five green/red checks per selected-strike leg (counts like CE 0G/5R):
price > session VWAP · TrendScalper > 0 · TS rising vs 3 bars ago ·
price > price 5 bars ago · price > volume POC.
- Neighbouring strikes (±2 steps) have only LTP snapshots in `strike_map`
  (no candles), so they appear as `strike_rows` with a parity-residual lean
  `(CE−PE) − (spot−strike)` and contribute only ±0.25 vote each; they do
  not change the 5-dot counts.
- Score = (CE green − PE green) + (CE TS − PE TS)/50 + neighbour votes.
  BULLISH ≥ 1.5, BEARISH ≤ −1.5, else NEUTRAL.

### Market Trend (`compute_market_trend`)
Weighted votes (positive = bullish), breakdown exposed in state/UI:
MultiTrend ±2 · TS dominance ±2 (|diff|≥35) or ±1 (≥10) ·
straddle raise ±1 · legs-vs-VWAP ±1 · spot vs zones ±2 beyond zone,
else ±1 vs zone midpoint (or vs selected strike if no zones set).
Label BULLISH net ≥ 2, BEARISH net ≤ −2, else NEUTRAL.
Confidence % = 50 + 45×|net|/8, capped 95.

## `/api/state` additions

```json
"phase1": {
  "straddle": {"value","vwap","tloc","tloc_upper","tloc_lower","trend",
               "raise_flag","ce_change_5","pe_change_5","slope_pct_5"},
  "multitrend": {"label","score","ce_green","ce_red","pe_green","pe_red",
                 "ce_dots","pe_dots","ce_checks","pe_checks","strike_rows"},
  "market_trend": {"label","confidence_pct","net_vote","votes"}
}
```

## Data needed
Existing only: selected-strike CE/PE 1-min OHLCV bars (with `ce_ts`/`pe_ts`
filled by the existing engine), `strike_map` LTPs, spot, zone_res/zone_sup.
No new API calls, so no extra Dhan rate-limit load.

## How to validate vs OptionStar
1. Run this copy in paper mode next to OptionStar on the phone, same
   index/strike/expiry.
2. At a noted time, screenshot OptionStar (Dual Chart: CALL/PUT POC, VWAP,
   STRADDLE TLOC, MultiTrend, Market Trend, CE/PE dots) and capture
   `/api/state` `phase1` at the same minute.
3. Compare: direction labels first (should agree most of the time), then
   TLOC vs STRADDLE TLOC offset, then dot counts. Tune thresholds
   (slope 0.2%, score 1.5, vote weights) from several samples — one
   screenshot is not enough.
4. Note OptionStar may use tick/order-flow data and different VWAP anchors,
   so exact value match is not expected; directional agreement is the goal.

## Known approximations / limitations
- TLOC here is straddle VWAP ± deviation band — OptionStar's TLOC formula
  is unknown; expect a systematic offset.
- Dots are 5 checks on the selected strike only; OptionStar's dots may be
  per-strike trend across the chain. Neighbour strikes are LTP-snapshot
  parity lean only (stale between chain loads, no trend).
- Confidence % is a vote-share heuristic, not a probability.
- Early session (< ~10 bars) values are noisy; POC/VWAP unstable.
- Phase 1 does not trade: signals/orders/risk/auth unchanged. Auth +
  risk-limit enforcement remain the separate next job before live reliance.

## Tests run
- `python3 -m py_compile app.py` — OK.
- Unit tests via AST extraction of the pure functions (importing app.py
  would start the worker thread and require dhanhq/Dhan): synthetic
  bullish (CE 5G/0R, PE 0G/5R, BULLISH 72.5%), bearish (mirror, BEARISH),
  flat (NEUTRAL/FLAT), put-raise (PUT RAISE, RISING, bands ordered),
  empty bars (NEUTRAL, no crash) — all passed.
- Live server / Dhan not run; UI not browser-tested.

## Validation sample 1 — 29 Dec 2026 18:15 IST (Ramesh screenshot)
OptionStar NIFTY DEC 25400 (expiry day, after close): Call Last Close 0.05, Put Last Close 222, CALL POC 0.95, PUT POC 79.25, STRADDLE TLOC 126.35, XRP 25.08, VIX Value 4.24, MultiTrend BEARISH, Market Trend BEARISH, CE 0G/5R, PE 5G/0R. Strike table 25300-25500: all CE Trend red, all PE Trend green. Meter column approx equals CE+PE premium per strike (25400: 0.05+221.95=222 vs Meter 221.90). Power History latest: Call Power -58,75,455, Put Power 31,13,513, Sentiment Call Sellers Strong, strength 85.4% bearish (partially visible).
Note: expiry-close extreme values; useful for direction/dots validation, not TLOC tuning. Need intraday samples on a non-expiry strike with matching /api/state phase1 capture.

## Validation sample 2 — 29 Dec 2026 18:19 IST (Ramesh screenshot)
OptionStar SENSEX 31DEC26 82100 (after close): Call Last Close 365, Put Last Close 283.95, straddle 648.95, CALL POC 381.05, PUT POC 311.85 (sum 692.90), STRADDLE TLOC 715.10, XRP -9.56, VIX Value 4.07, MultiTrend BEARISH, Market Trend BULLISH, CE 5G/0R, PE 0G/5R. Strike table 81900-82300: all CE Trend green, all PE Trend red. Power latest: Call 39,147, Put -45,781, Put Sellers Strong.
Key learnings: (1) MultiTrend can diverge from Market Trend/dots (BEARISH vs BULLISH here) - MultiTrend is likely index/multi-timeframe trend, Market Trend is options-leg trend; our Phase 1 conflates them and needs splitting. (2) Meter column approx = |spot - strike| (82200: spot ~82182, Meter 16.45; 82100 Meter 81.05), not straddle. (3) TLOC 715.10 is above current straddle 648.95 and near CALL POC+PUT POC 692.90; straddle VWAP hypothesis plausible.
