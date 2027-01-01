import os
import re
import time
import math
import threading
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timezone, timedelta
from flask import Flask, request, jsonify, render_template_string
from functools import wraps
from dhanhq import dhanhq

app = Flask(__name__)
IST = timezone(timedelta(hours=5, minutes=30))
lock = threading.Lock()
# START/load speed (31 Dec): single-flight refresh coalescing so
# worker(5s)+cfg+START threads never pile up parallel Dhan bursts
# (rate-limit queue was making START/data take ~1 min).
_refresh_guard = threading.Lock()
_refresh_state = {"running": False, "pending": False}
_expiry_cache = {}   # (index,date) -> [expiries]; skip expiry_list repeat
_bars_cache = {"key": "", "bars": []}  # incremental intraday merge
_load_timing = {}

CLIENT_ID = "1106455254"
APP_PASSWORD = os.environ.get("APP_PASSWORD", "").strip()  # optional; set on Render to protect POST endpoints
dhan_client = {"api": None, "token": ""}

INDEX_CFG = {
    "NIFTY":  {"spot_id": "13", "idx_exch": "IDX_I", "seg": "NSE_FNO", "exch_str": "NSE", "step": 50,  "lot": 65},
    "SENSEX": {"spot_id": "51", "idx_exch": "IDX_I", "seg": "BSE_FNO", "exch_str": "BSE", "step": 100, "lot": 20},
}

state = {
    "index": "NIFTY",
    "spot": 0.0,
    "atm": 0,
    "selected_strike": 0,
    "auto_strike": False,
    "strikes": list(),
    "strike_map": dict(),
    "expiries": list(),
    "selected_exp": "",
    "auto_trade": False,
    "stopped": True,
    "scalp_on": False,
    "scalp_pts": 10.0,
    "orb_hr": 9,
    "orb_min": 15,
    "orb_period": 5,
    "zone_res": 0.0,
    "zone_sup": 0.0,
    "opt_zone_res": 0.0,
    "opt_zone_sup": 0.0,
    "zone_alert": "",
    "live_orb": {"date": "", "strike": 0, "win_key": "", "ce_hi": 0.0, "ce_lo": 0.0, "pe_hi": 0.0, "pe_lo": 0.0},
    "nifty_lots": 1,
    "sensex_lots": 1,
    "max_trades": 3,  # risk rule: max 3 trades/day (was 25)
    "start_hm": "09:15",
    "last_order_hm": "",
    "strike_trade_count": 0,
    "next_prod": "INTRA",
    "trades_today": 0,
    "base_strike": 0, "base_spot": 0.0,
    "auth_required": bool(APP_PASSWORD),
    "auth_warning": "" if APP_PASSWORD else "APP_PASSWORD not set: POST endpoints are open. Set APP_PASSWORD env on Render before live use.",
    "risk": {"auto_lots": 1, "max_trades_day": 3, "max_consecutive_losses": 2,
             "daily_loss_stop_rs": -2500, "blocked": False, "reason": "",
             "consecutive_losses": 0, "net_rs": 0.0},
    "live_pos": None, "live_order_error": "", "data_warning": "",
    "data_context": {"index": "", "strike": 0, "exp": "", "date": "", "pending": True},  # header/data parity guard (31 Dec)
    "order_logs": list(),
    "last_update": "Paste Dhan Token & Click Connect",
    "ce_ltp": 0.0, "pe_ltp": 0.0, "ce_open": 0.0, "pe_open": 0.0, "ce_ltp_colour": "red", "pe_ltp_colour": "red",
    "ui_config": {"show_dex": False, "show_dom": False, "show_smi": False, "show_cpr": False},
    # Simple-rule % config (Ramesh 31 Dec): configurable in UI, defaults
    # target 10%, range-bound/2nd+ trade 5%, percent SL 8% (swing preferred).
    "simple_config": {"target_pct": 10.0, "target_pct_small": 5.0, "sl_pct": 8.0, "trail_mode": "trend", "trail_step_pct": 5.0, "max_trades_history": 0, "max_trades_live": 3, "entry_until": "15:15"},  # 0 history = unlimited till entry_until
    # Manual POC override (Ramesh 31 Dec): OptionStar POC typed in UI.
    # 0 = auto (candle/tick) for that leg; >0 overrides entry + display.
    "manual_poc": {"ce": 0.0, "pe": 0.0},
    "manual_poc_store": {},  # same-day per index/strike/expiry (31 Dec persist fix)
    "cpr_prev": {"high": 0.0, "low": 0.0, "close": 0.0},
    "chart": list(),
    "pnl": {
        "net_pts": 0.0, "net_rs": 0.0, "wins": 0, "losses": 0,
        "open_pts": 0.0, "open_rs": 0.0, "history": list(),
        "live_history": list(), "live_net_rs": 0.0, "live_trades": 0,
        "history_trades": 0, "history_from": "09:15", "live_from": "09:15"
    },
    "sig": {
        "status": "🛑 STOPPED · CLICK START TO BEGIN", "bg": "#991b1b", "dir": 0, "trades": 0,
        "entry": 0.0, "sl": 0.0, "sl_pts": 0.0, "peak": 0.0, "side": "", "time": "--:--", "trail_sl": 0.0, "profit_trail_active": False, "locked_pts": 0.0, "locked_rs": 0.0, "peak_profit_pts": 0.0, "swing_low": 0.0, "swing_sl": 0.0, "step_trail_sl": 0.0, "sl_source": "", "exit_reason": "", "last_exit_reason": "",
        "ce_mid": 0.0, "pe_mid": 0.0, "ce_vwap": 0.0, "pe_vwap": 0.0,
        "ce_ts": 0.0, "pe_ts": 0.0, "pills": list(), "markers": list(),
        "smi_hold": False, "smi_strong_dir": 0, "smi_label": "WAIT"
    },
    # Phase 1 (OptionStar-style approximations, additive only - see PHASE1_NOTES.md).
    # Existing fields above are unchanged so external monitors keep working.
    "phase1": {
        "straddle": {"value": 0.0, "vwap": 0.0, "tloc": 0.0, "tloc_upper": 0.0,
                     "tloc_lower": 0.0, "trend": "FLAT", "raise_flag": "NONE",
                     "ce_change_5": 0.0, "pe_change_5": 0.0, "slope_pct_5": 0.0},
        "multitrend": {"label": "NEUTRAL", "score": 0.0, "ce_green": 0, "ce_red": 5,
                       "pe_green": 0, "pe_red": 5, "ce_dots": "RRRRR", "pe_dots": "RRRRR",
                       "ce_checks": list(), "pe_checks": list(), "strike_rows": list()},
        "market_trend": {"label": "NEUTRAL", "confidence_pct": 50.0, "net_vote": 0.0,
                         "votes": list()},
        # Phase 2 simple view (additive): header legs, strike table, power.
        "ce_last": 0.0, "pe_last": 0.0, "ce_poc": 0.0, "pe_poc": 0.0, "poc_method": {"ce":"candle","pe":"candle"}, "manual_poc": {"ce": 0.0, "pe": 0.0}, "poc_auto": {"ce": 0.0, "pe": 0.0}, "tick_profile": {},
        "ce_vwap": 0.0, "pe_vwap": 0.0,
        "legs": {"ce_last": 0.0, "pe_last": 0.0, "ce_poc": 0.0,
                 "pe_poc": 0.0, "ce_vwap": 0.0, "pe_vwap": 0.0},
        "strike_table": list(),
        "power": {"call_power": 0, "put_power": 0, "sentiment": "Neutral",
                  "history": list()},
        "cvd": {"ce": 0, "pe": 0, "ce_change_5": 0, "pe_change_5": 0,
                "ce_colour": "red", "pe_colour": "red",
                "ce_trend": "FLAT", "pe_trend": "FLAT",
                "signal_label": "WAIT", "label_since": ""},
        "cvd_alert": {"active": False, "id": "", "leg": "", "direction": "",
                      "message": "", "time": "", "value": 0, "prev_value": 0,
                      "ce": None, "pe": None},
        "retest_alert": {"active": False, "id": "", "leg": "", "kind": "",
                         "level": 0.0, "ltp": 0.0, "distance_pts": 0.0,
                         "distance_pct": 0.0, "threshold_pts": 0.0,
                         "side": "", "colour": "", "message": "",
                         "time": "", "alerts": list()},
        "cpr": {"pivot": 0.0, "bc": 0.0, "tc": 0.0, "top": 0.0, "bottom": 0.0, "width": 0.0, "width_pct": 0.0, "width_class": "NO DATA", "position": "UNKNOWN", "mode": "WAIT", "bias": "WAIT", "entry_rule": "Enter prev day High/Low/Close or wait for data", "exit_rule": "No CPR trade", "source": "none", "prev_high": 0.0, "prev_low": 0.0, "prev_close": 0.0, "spot": 0.0},
        "smi": {"enabled": True, "value": 0.0, "bias": 0.0, "bias_ema": 0.0, "bias_pct": 0,
                "call_share": 50.0, "put_share": 50.0,
                "volume_multiple": 1.0, "diamond": False, "diamond_dir": 0,
                "recent_diamond_dir": 0, "diamond_age": None,
                "diamond_time": "", "strong_dir": 0, "label": "WAIT",
                "hold_dir": 0, "series": list()},
        # Phase 3 (additive): DEX volume profile + DOM approx.
        "dex": {"ce": list(), "pe": list(), "ce_poc": 0.0, "pe_poc": 0.0,
                "ce_total_vol": 0, "pe_total_vol": 0, "net": 0},
        "direction": "WAIT", "simple_rule": {"label":"WAIT","strong_dir":0,"range_bound":False,"target_pct_next":10.0,"ce":{},"pe":{}}, "data_quality": {"parity_residual":0.0,"warning":""}, "msv": {"label": "NEUTRAL", "rows": list(), "ce_score": 0.0, "pe_score": 0.0, "note": "approx"},
        "str_zero": {"value": 0.0, "label": "WAIT", "raw_label": "WAIT", "series": list()},
        "poc_history": list(),
        "dom": {"label": "DOM (approx, 15m candle volume split)",
                "ce_buy_vol": 0, "ce_sell_vol": 0, "pe_buy_vol": 0,
                "pe_sell_vol": 0, "ce_net": 0, "pe_net": 0, "bars": 0},
    }
}

def log_order(msg):
    ts = datetime.now(IST).strftime("%H:%M:%S")
    state["order_logs"].insert(0, f"[{ts}] {msg}")
    del state["order_logs"][18:]

def require_app_password(fn):
    """Optional server-side auth for POST endpoints.

    If APP_PASSWORD env is set, POSTs need header X-App-Password matching it
    (browser prompts once and stores it in sessionStorage). If not set,
    behaviour is unchanged (Ramesh workflow) but state carries a warning.
    """
    @wraps(fn)
    def wrapper(*args, **kwargs):
        if APP_PASSWORD and request.headers.get("X-App-Password", "") != APP_PASSWORD:
            return jsonify({"ok": False, "error": "app password required"}), 401
        return fn(*args, **kwargs)
    return wrapper

def place_dhan_mkt(txn, sec_id, qty, exch_str, prod_mode, label):
    api = dhan_client["api"]
    if not api:
        return False
    try:
        seg_val = api.NSE_FNO if exch_str == "NSE" else api.BSE_FNO
        prod_val = api.INTRA if prod_mode == "INTRA" else api.MARGIN
        resp = api.place_order(
            security_id=str(sec_id),
            exchange_segment=seg_val,
            transaction_type=api.BUY if txn == "B" else api.SELL,
            quantity=int(qty),
            order_type=api.MARKET,
            product_type=prod_val,
            price=0,
            validity=api.DAY
        )
        ok = isinstance(resp, dict) and str(resp.get("status", "")).lower() == "success"
        rem = resp.get("remarks", resp.get("data", resp)) if isinstance(resp, dict) else resp
        # Full Dhan remarks: DH-905 is generic (Input_Exception / Invalid
        # IP) - truncating at 55 chars hid error_message on 1 Jan, so the
        # exact rejection reason was invisible. Keep whole message.
        detail = "OK" if ok else str(rem)[:400]
        log_order(f"{label} [{prod_mode}] ({txn} {qty} sec={sec_id} seg={seg_val}) -> {detail}")
        with lock:
            state["live_order_error"] = "" if ok else detail
            if not ok:
                # Live rejection (e.g. DH-905 static-IP): stop auto so app
                # does not keep signalling/counting trades with no Dhan fill.
                state["auto_trade"] = False
                log_order("⛔ LIVE ORDER REJECTED -> AUTO OFF. Check Dhan static IP / remarks, fix, then GO LIVE again.")
        return ok
    except Exception as e:
        log_order(f"ERR {label}: {str(e)[:400]}")
        with lock:
            state["live_order_error"] = str(e)[:400]
            state["auto_trade"] = False
        return False
# ============================================================================
# PHASE 1: OptionStar-style indicators (APPROXIMATIONS - validate vs screenshots)
# ----------------------------------------------------------------------------
# These are deterministic re-implementations from the data this app already
# has (1-min CE/PE OHLCV bars for the selected strike + strike_map LTP
# snapshot). They are NOT OptionStar's proprietary formulas and will not
# match OptionStar values exactly. Tune thresholds by comparing, at the same
# time/strike, against OptionStar screenshots (POC, VWAP, STRADDLE TLOC,
# MultiTrend/Market Trend, CE/PE dots). See PHASE1_NOTES.md.
# All functions below are pure (no state, no network, no orders) so they can
# be unit-tested with synthetic bars.
# ============================================================================

def _poc_bin_width(px):
    """Adaptive POC bin width: 0.5pt deep-OTM, 1pt normal/Sensex.
    31 Dec Sensex 81800: 0.5pt bins fragmented expiry volume (top bin
    only ~2% of session) and POC sat 180/225 vs OptionStar 220.75/262;
    1pt bins + kernel smoothing (below) group the value cluster."""
    return 0.5 if float(px or 0) < 80 else 1.0

def _poc_challenger(bins):
    """Kernel-smoothed POC challenger: score = bin + 0.5x neighbours
    (+/-1 bin) + 0.25x (+/-2 bins). Footprint value clusters span
    several rupees on expiry; single-bin max is noise. Returns
    (poc_price, smoothed_score_of_poc, scores dict)."""
    if not bins: return 0.0, 0.0, {}
    width = 0.5 if any(abs(px*2-round(px*2))>1e-9 or (round(px*2)%2==1) for px in bins) else 1.0
    scores = {}
    for px, v in bins.items():
        scores[px] = (v + 0.5*(bins.get(round(px-width,2),0.0)+bins.get(round(px+width,2),0.0))
                      + 0.25*(bins.get(round(px-2*width,2),0.0)+bins.get(round(px+2*width,2),0.0)))
    poc = max(scores, key=scores.get)
    return poc, scores[poc], scores

def _bar_profile_bins(bar, leg):
    """Hybrid volume-by-price contribution of ONE candle.

    65% of volume at the close bin + 35% distributed triangularly across
    the low-high range toward anchor 0.5*close + 0.5*typical price,
    in adaptive bins (_poc_bin_width). Early-session anchor weight:
    bars <=09:30 x1.15, <=10:00 x1.05 (OptionStar POC anchors early:
    Sensex PE POC 262 held while later expiry volume piled at 218-225;
    Nifty PUT POC 123 anchored 09:17). Why hybrid (30 Dec live):
    close-only CALL 209 (OptionStar 208.80) but PUT 108 (123); full
    range distribution broke CALL live (111.5). Approx of footprint.
    Returns (bins dict, weighted volume).
    """
    if leg == "ce":
        hk, lk, ck, vk = "ch", "cl", "cc", "cv"
    else:
        hk, lk, ck, vk = "ph", "pl", "pc", "pv"
    close = float(bar.get(ck, 0.0) or 0.0)
    if close <= 0:
        return {}, 0.0
    high = float(bar.get(hk, close) or close)
    low = float(bar.get(lk, close) or close)
    if high < low:
        high, low = low, high
    vol = max(float(bar.get(vk, 0) or 0), 0.0) or 1.0
    _t = str(bar.get("t", ""))
    if _t and _t <= "09:30": vol *= 1.15
    elif _t and _t <= "10:00": vol *= 1.05
    width = _poc_bin_width(close)
    def _bin(x): return round(round(x / width) * width, 2)
    bins = {}
    bins[_bin(close)] = bins.get(_bin(close), 0.0) + 0.65 * vol
    typical = (high + low + close) / 3.0
    anchor = 0.5 * close + 0.5 * typical
    rng = max(high - low, 0.0)
    lo_bin, hi_bin = _bin(low), _bin(high)
    if hi_bin <= lo_bin or rng < width:
        bins[_bin(anchor)] = bins.get(_bin(anchor), 0.0) + 0.35 * vol
    else:
        weights = []
        px = lo_bin
        while px <= hi_bin + 1e-9:
            w = max(0.05, 1.0 - abs(px - anchor) / max(rng, 1.0))
            weights.append((round(px, 2), w))
            px += width
        wsum = sum(w for _, w in weights) or 1.0
        for px, w in weights:
            bins[px] = bins.get(px, 0.0) + 0.35 * vol * w / wsum
    return bins, vol


def _volume_profile_bins(bars, leg):
    """Session volume-by-price bins (hybrid, see _bar_profile_bins).
    Returns (bins dict, total_volume)."""
    bins = {}; total = 0.0
    for b in bars or []:
        contrib, vol = _bar_profile_bins(b, leg)
        for px, v in contrib.items():
            bins[px] = bins.get(px, 0.0) + v
        total += vol
    return bins, total


def _developing_poc(bars, leg, margin=1.25):
    """Developing POC with hysteresis, replayed over session bars.

    POC anchors early and only shifts when a challenger bin's cumulative
    volume exceeds the current POC bin by `margin` (15%) - mirroring
    OptionStar POC History 30 Dec: CALL 159.75 held till 10:18 then
    flipped to 208.80 when that level's volume clearly overtook; later
    heavy low-price volume did NOT drag POC back down to ~111.
    Deterministic/stateless: replaying the selected strike's session
    bars each refresh gives the same POC, and strike/day change resets
    naturally (new bars). Returns (poc, bins, total_volume).
    """
    bins = {}; total = 0.0; poc = 0.0
    for b in bars or []:
        contrib, vol = _bar_profile_bins(b, leg)
        if not contrib:
            continue
        for px, v in contrib.items():
            bins[px] = bins.get(px, 0.0) + v
        total += vol
        challenger, ch_score, scores = _poc_challenger(bins)
        if poc == 0.0 or challenger == poc:
            poc = challenger
        elif ch_score > scores.get(poc, 0.0) * margin:
            poc = challenger
    return poc, bins, total


def _leg_vwap_poc(bars, leg):
    """Session VWAP (typical price) and developing volume POC for one
    leg ('ce'/'pe'). POC = hybrid bins + 15% hysteresis
    (_developing_poc); VWAP maths unchanged."""
    if leg == "ce":
        hk, lk, ck, vk = "ch", "cl", "cc", "cv"
    else:
        hk, lk, ck, vk = "ph", "pl", "pc", "pv"
    sum_pv = sum_v = 0.0
    for b in bars or []:
        vol = max(float(b.get(vk, 1.0) or 1.0), 1.0)
        close = float(b.get(ck, 0.0) or 0.0)
        typical = (float(b.get(hk, close) or close) + float(b.get(lk, close) or close) + close) / 3.0
        sum_pv += typical * vol
        sum_v += vol
    vwap = (sum_pv / sum_v) if sum_v > 0 else 0.0

    poc, _, _ = _developing_poc(bars, leg)
    return vwap, poc

# --- Tick volume-by-price profile (PUT POC fix, 30 Dec) -------------------
# Ramesh Dhan Data APIs subscribed (Live Market Feed / Depth 20 / Greeks).
# No extra API calls: reuse existing quote_data poll (~2s in worker).
# Each poll: delta volume = cumulative traded volume change (or LTQ if
# cumulative absent), assigned to current LTP 0.5-pt bin. POC = max bin
# with 15% hysteresis. Early anchor: volume before 09:22 weighted x1.25,
# 09:22-09:31 x1.10 (OptionStar POC anchors early, e.g. PUT 123 at 09:17).
# Tick CVD: uptick delta +, downtick -, zero-tick carries last direction.
# NOTE: 2s quote polling is sampled ticks, not true tick-by-tick; exact
# footprint/CVD needs Dhan Live Market Feed websocket later (documented).
_tick_profile = {"key": "", "ce": None, "pe": None}
def _tick_leg_new():
    return {"bins": {}, "total": 0.0, "raw_total": 0.0, "ticks": 0,
            "last_cum_vol": None, "last_px": 0.0, "last_dir": 0,
            "cvd": 0.0, "poc": 0.0, "alert": None, "label_since": ""}
def _quote_volume(q):
    """(cumulative_volume, last_traded_qty) from Dhan quote dict, robust
    to field-name variants. Returns (None, 0) if absent."""
    if not isinstance(q, dict): return None, 0.0
    cum = None
    for k in ("volume","traded_volume","total_traded_volume","volume_traded_today",
              "total_volume","cum_volume","cumulative_volume"):
        if q.get(k) is not None:
            try: cum = float(q[k]); break
            except Exception: pass
    ltq = 0.0
    for k in ("last_traded_quantity","ltq","last_quantity","last_traded_qty","quantity"):
        if q.get(k) is not None:
            try: ltq = float(q[k]); break
            except Exception: pass
    return cum, ltq
def _tick_update(context_key, leg, px, cum_vol, ltq, hm):
    """Accumulate one quote poll into tick profile for leg ce/pe."""
    if _tick_profile["key"] != context_key:
        _tick_profile.update({"key": context_key, "ce": _tick_leg_new(), "pe": _tick_leg_new()})
    st = _tick_profile[leg]
    px = float(px or 0)
    if px <= 0: return st
    if cum_vol is not None and st["last_cum_vol"] is not None:
        delta = cum_vol - st["last_cum_vol"]
        if delta < 0: delta = ltq or 0.0  # volume reset / new session
    elif cum_vol is not None:
        delta = ltq or 0.0  # first poll: do NOT dump whole day volume at one price
    else:
        delta = ltq or 0.0
    if cum_vol is not None: st["last_cum_vol"] = cum_vol
    if delta <= 0:
        st["last_px"] = px; return st
    # Cap a single 2s sample to avoid one poll dominating (feed glitch)
    weight = 1.25 if hm <= "09:21" else (1.10 if hm <= "09:31" else 1.0)
    bin_px = round(px * 2.0) / 2.0
    st["bins"][bin_px] = st["bins"].get(bin_px, 0.0) + delta * weight
    st["total"] += delta * weight; st["raw_total"] += delta; st["ticks"] += 1
    # POC with 15% hysteresis
    challenger = max(st["bins"], key=st["bins"].get)
    if st["poc"] == 0.0 or challenger == st["poc"] or st["bins"][challenger] > st["bins"].get(st["poc"],0.0)*1.35:
        st["poc"] = challenger
    # Tick CVD (tick rule, zero-tick carry)
    if st["last_px"] and px > st["last_px"]: direction = 1
    elif st["last_px"] and px < st["last_px"]: direction = -1
    else: direction = st["last_dir"]
    if direction: st["last_dir"] = direction
    prev_cvd = st["cvd"]
    st["cvd"] += direction * delta
    if (prev_cvd < 0 <= st["cvd"]) or (prev_cvd > 0 >= st["cvd"]):
        d = "above" if st["cvd"] >= prev_cvd else "below"
        name = "CALL" if leg == "ce" else "PUT"
        icon = "🟢" if d == "above" else "🔴"
        st["alert"] = {"leg": leg, "direction": d, "time": hm,
            "id": f"tick-{leg}-{d}-{hm}-{st['ticks']}",
            "message": f"{icon} {name} CVD crossed {d} ZERO · {hm} (tick)",
            "value": int(round(st["cvd"])), "prev_value": int(round(prev_cvd))}
    st["last_px"] = px
    return st
def _tick_snapshot():
    out = {}
    for leg in ("ce","pe"):
        st = _tick_profile.get(leg) or _tick_leg_new()
        out[leg] = {"poc": round(st["poc"],2), "total": st["total"],
                    "raw_total": st["raw_total"], "ticks": st["ticks"],
                    "cvd": int(round(st["cvd"])), "bins": dict(st["bins"]),
                    "alert": st["alert"]}
    return out
def _tick_ready(tick_leg, candle_total):
    """Tick POC trusted only if it captured a meaningful share of session
    volume (started early / running long). Midday restart -> candle POC."""
    if not tick_leg or tick_leg.get("poc",0) <= 0: return False
    # 31 Dec bug: sampled quote profile became "ready" at only 15% of
    # session volume and shifted CE POC 177.5 -> 163 (OptionStar 176.80;
    # candle POC was correct). Tick override only when it captured most
    # of the session; otherwise candle hybrid POC is primary.
    if tick_leg.get("ticks",0) < 300: return False
    if candle_total and candle_total > 0:
        return tick_leg.get("raw_total",0) >= 0.60 * candle_total
    return tick_leg.get("raw_total",0) >= 200000


def compute_straddle(bars):
    """STR / straddle value, VWAP, TLOC-style level, trend and raise flag.

    Approximation formulas (documented for validation):
      straddle_t      = CE close_t + PE close_t
      straddle VWAP   = sum(typical_straddle_t * (CE vol_t + PE vol_t))
                        / sum(CE vol_t + PE vol_t)
                        where typical_straddle = CE typical + PE typical.
                        (Volume-weighted; if volumes are missing/1 the
                        weights degrade to a typical-price average.)
      TLOC            = straddle VWAP (the 'fair' straddle level)
      TLOC bands      = TLOC +/- 1.0 * stdev(straddle_t - VWAP_t) over the
                        session so far (deviation band, min width 0.5 pts)
      trend           = RISING  if value > TLOC and 5-bar slope > +0.2%
                        FALLING if value < TLOC and 5-bar slope < -0.2%
                        else FLAT
      raise_flag      = which leg drove the last 5 bars: if the straddle
                        rose and PE contributed more of the rise -> PUT RAISE;
                        if CE contributed more -> CALL RAISE; if the straddle
                        fell -> DECAY; else NONE.
    """
    empty = {"value": 0.0, "vwap": 0.0, "tloc": 0.0, "tloc_upper": 0.0,
             "tloc_lower": 0.0, "trend": "FLAT", "raise_flag": "NONE",
             "ce_change_5": 0.0, "pe_change_5": 0.0, "slope_pct_5": 0.0}
    if not bars:
        return empty
    sum_pv = sum_v = 0.0
    deviations = list()
    straddle_series = list()
    for b in bars:
        cc, pc = float(b.get("cc", 0.0) or 0.0), float(b.get("pc", 0.0) or 0.0)
        ce_typ = (float(b.get("ch", cc) or cc) + float(b.get("cl", cc) or cc) + cc) / 3.0
        pe_typ = (float(b.get("ph", pc) or pc) + float(b.get("pl", pc) or pc) + pc) / 3.0
        vol = max(float(b.get("cv", 1.0) or 1.0), 1.0) + max(float(b.get("pv", 1.0) or 1.0), 1.0)
        sum_pv += (ce_typ + pe_typ) * vol
        sum_v += vol
        vwap_so_far = sum_pv / sum_v if sum_v > 0 else 0.0
        value = cc + pc
        straddle_series.append(value)
        deviations.append(value - vwap_so_far)
    value = straddle_series[-1]
    vwap = sum_pv / sum_v if sum_v > 0 else 0.0
    if deviations:
        mean_dev = sum(deviations) / len(deviations)
        var = sum((d - mean_dev) ** 2 for d in deviations) / len(deviations)
        band = max(math.sqrt(var), 0.5)
    else:
        band = 0.5
    lookback = min(5, len(bars) - 1)
    if lookback > 0:
        ref = bars[-1 - lookback]
        ce_change = float(bars[-1].get("cc", 0.0) or 0.0) - float(ref.get("cc", 0.0) or 0.0)
        pe_change = float(bars[-1].get("pc", 0.0) or 0.0) - float(ref.get("pc", 0.0) or 0.0)
        ref_straddle = straddle_series[-1 - lookback]
        slope_pct = ((value - ref_straddle) / ref_straddle * 100.0) if ref_straddle > 0 else 0.0
    else:
        ce_change = pe_change = slope_pct = 0.0
    if value > vwap and slope_pct > 0.2:
        trend = "RISING"
    elif value < vwap and slope_pct < -0.2:
        trend = "FALLING"
    else:
        trend = "FLAT"
    straddle_change = ce_change + pe_change
    if straddle_change > 0 and pe_change > ce_change and pe_change > 0:
        raise_flag = "PUT RAISE"
    elif straddle_change > 0 and ce_change > pe_change and ce_change > 0:
        raise_flag = "CALL RAISE"
    elif straddle_change < 0:
        raise_flag = "DECAY"
    else:
        raise_flag = "NONE"
    return {"value": round(value, 2), "vwap": round(vwap, 2), "tloc": round(vwap, 2),
            "tloc_upper": round(vwap + band, 2), "tloc_lower": round(vwap - band, 2),
            "trend": trend, "raise_flag": raise_flag,
            "ce_change_5": round(ce_change, 2), "pe_change_5": round(pe_change, 2),
            "slope_pct_5": round(slope_pct, 3)}


def _leg_checks(bars, leg, poc_override=0.0):
    """Five deterministic green/red checks for one leg (OptionStar-dot style).

    Checks: 1) price > session VWAP   2) TrendScalper > 0
            3) TS rising vs 3 bars ago 4) price > price 5 bars ago (slope)
            5) price > volume POC
    Returns (checks list of dicts, green_count, ts_now, price, vwap).
    """
    ck, tk = ("cc", "ce_ts") if leg == "ce" else ("pc", "pe_ts")
    if not bars:
        names = ["price>VWAP", "TS>0", "TS rising", "slope 5m up", "price>POC"]
        return ([{"name": n, "green": False} for n in names], 0, 0.0, 0.0, 0.0)
    vwap, poc = _leg_vwap_poc(bars, leg)
    if poc_override and poc_override > 0: poc = float(poc_override)
    price = float(bars[-1].get(ck, 0.0) or 0.0)
    ts_now = float(bars[-1].get(tk, 0.0) or 0.0)
    ts_ref = float(bars[-1 - min(3, len(bars) - 1)].get(tk, 0.0) or 0.0)
    px_ref = float(bars[-1 - min(5, len(bars) - 1)].get(ck, price) or price)
    raw = [
        ("price>VWAP", price > vwap > 0),
        ("TS>0", ts_now > 0),
        ("TS rising", ts_now > ts_ref),
        ("slope 5m up", price > px_ref),
        ("price>POC", price > poc > 0),
    ]
    checks = [{"name": n, "green": bool(g)} for n, g in raw]
    return checks, sum(1 for c in checks if c["green"]), ts_now, price, vwap


def compute_multitrend(bars, strike_map=None, selected_strike=0, step=50, spot=0.0, poc_map=None):
    """MultiTrend label + CE/PE green-red dot counts (approximation).

    Selected-strike legs get the 5 checks in _leg_checks (counts like
    CE 0G/5R, PE 5G/0R as in OptionStar screenshots). Neighbouring strikes
    (+/- 2 steps) only have an LTP snapshot in strike_map (no candles), so
    they are reported as strike_rows with a snapshot lean for context and a
    small +/-0.25 vote each; they do NOT change the 5-dot counts.
    Snapshot lean: parity residual (CE-PE) - (spot-strike); positive means
    calls are rich vs puts for that strike -> CALL lean, negative -> PUT.
    Score = (ce_green - pe_green) + (ce_ts - pe_ts)/50 + neighbour votes.
    Label: BULLISH if score >= 1.5, BEARISH if score <= -1.5, else NEUTRAL.
    """
    ce_checks, ce_green, ce_ts, _ce_px, _ce_vw = _leg_checks(bars, "ce", (poc_map or {}).get("ce",0))
    pe_checks, pe_green, pe_ts, _pe_px, _pe_vw = _leg_checks(bars, "pe", (poc_map or {}).get("pe",0))
    strike_rows = list()
    neighbour_vote = 0.0
    if strike_map and selected_strike and step:
        for offset in (-2, -1, 0, 1, 2):
            strike = int(selected_strike) + offset * int(step)
            legs = strike_map.get(str(strike))
            if not legs:
                continue
            ce_ltp = float(legs.get("ce_ltp", 0.0) or 0.0)
            pe_ltp = float(legs.get("pe_ltp", 0.0) or 0.0)
            residual = (ce_ltp - pe_ltp) - (float(spot or 0.0) - strike) if spot else 0.0
            lean = "CALL" if residual > 1.0 else ("PUT" if residual < -1.0 else "FLAT")
            if offset != 0:
                neighbour_vote += 0.25 if lean == "CALL" else (-0.25 if lean == "PUT" else 0.0)
            strike_rows.append({"strike": strike, "ce_ltp": round(ce_ltp, 2),
                                "pe_ltp": round(pe_ltp, 2),
                                "parity_residual": round(residual, 2), "lean": lean})
    score = (ce_green - pe_green) + (ce_ts - pe_ts) / 50.0 + neighbour_vote
    label = "BULLISH" if score >= 1.5 else ("BEARISH" if score <= -1.5 else "NEUTRAL")
    return {"label": label, "score": round(score, 2),
            "ce_green": ce_green, "ce_red": 5 - ce_green,
            "pe_green": pe_green, "pe_red": 5 - pe_green,
            "ce_dots": "".join("G" if c["green"] else "R" for c in ce_checks),
            "pe_dots": "".join("G" if c["green"] else "R" for c in pe_checks),
            "ce_checks": ce_checks, "pe_checks": pe_checks,
            "strike_rows": strike_rows}


def compute_market_trend(bars, multitrend, straddle, spot=0.0,
                         selected_strike=0, zone_res=0.0, zone_sup=0.0):
    """Market Trend label + confidence % from weighted votes (approximation).

    Votes (positive = bullish):
      MultiTrend label            +/-2   (score sign if label NEUTRAL: +/-1)
      TS dominance (ce_ts-pe_ts)  +/-2 if |diff|>=35, +/-1 if |diff|>=10
      Straddle raise flag         CALL RAISE +1 / PUT RAISE -1 (DECAY 0)
      Legs vs VWAP                CE>VWAP & PE<VWAP +1; opposite -1
      Spot vs zones/strike        beyond zone +/-2; else side of zone
                                  midpoint or selected strike +/-1
    Label: BULLISH net>=2, BEARISH net<=-2, else NEUTRAL.
    Confidence = 50 + 45*|net|/total_possible_weight, capped at 95.
    """
    votes = list()

    def add(name, value, detail):
        votes.append({"name": name, "vote": float(value), "detail": detail})

    mt_label = (multitrend or dict()).get("label", "NEUTRAL")
    mt_score = float((multitrend or dict()).get("score", 0.0) or 0.0)
    if mt_label == "BULLISH":
        add("MultiTrend", 2, "BULLISH score %.2f" % mt_score)
    elif mt_label == "BEARISH":
        add("MultiTrend", -2, "BEARISH score %.2f" % mt_score)
    elif mt_score != 0:
        add("MultiTrend", 1 if mt_score > 0 else -1, "NEUTRAL lean score %.2f" % mt_score)
    else:
        add("MultiTrend", 0, "NEUTRAL")

    ce_ts = float(bars[-1].get("ce_ts", 0.0) or 0.0) if bars else 0.0
    pe_ts = float(bars[-1].get("pe_ts", 0.0) or 0.0) if bars else 0.0
    ts_diff = ce_ts - pe_ts
    if abs(ts_diff) >= 35:
        add("TS dominance", 2 if ts_diff > 0 else -2, "CE TS %.0f vs PE TS %.0f" % (ce_ts, pe_ts))
    elif abs(ts_diff) >= 10:
        add("TS dominance", 1 if ts_diff > 0 else -1, "CE TS %.0f vs PE TS %.0f" % (ce_ts, pe_ts))
    else:
        add("TS dominance", 0, "CE TS %.0f vs PE TS %.0f" % (ce_ts, pe_ts))

    raise_flag = (straddle or dict()).get("raise_flag", "NONE")
    add("Straddle raise", 1 if raise_flag == "CALL RAISE" else (-1 if raise_flag == "PUT RAISE" else 0),
        "%s, STR %s vs TLOC %s" % (raise_flag, (straddle or dict()).get("value", 0),
                                    (straddle or dict()).get("tloc", 0)))

    if bars:
        ce_vwap, _ = _leg_vwap_poc(bars, "ce")
        pe_vwap, _ = _leg_vwap_poc(bars, "pe")
        cc = float(bars[-1].get("cc", 0.0) or 0.0)
        pc = float(bars[-1].get("pc", 0.0) or 0.0)
        if cc > ce_vwap > 0 and pc < pe_vwap:
            add("Legs vs VWAP", 1, "CE above VWAP, PE below VWAP")
        elif pc > pe_vwap > 0 and cc < ce_vwap:
            add("Legs vs VWAP", -1, "PE above VWAP, CE below VWAP")
        else:
            add("Legs vs VWAP", 0, "both legs same side of VWAP")
    else:
        add("Legs vs VWAP", 0, "no bars")

    spot = float(spot or 0.0)
    zone_res, zone_sup = float(zone_res or 0.0), float(zone_sup or 0.0)
    if spot > 0 and zone_res > 0 and spot > zone_res:
        add("Spot vs zones", 2, "spot %.1f above resistance %.1f" % (spot, zone_res))
    elif spot > 0 and zone_sup > 0 and spot < zone_sup:
        add("Spot vs zones", -2, "spot %.1f below support %.1f" % (spot, zone_sup))
    elif spot > 0 and zone_res > 0 and zone_sup > 0:
        mid = (zone_res + zone_sup) / 2.0
        add("Spot vs zones", 1 if spot > mid else -1,
            "spot %.1f vs zone midpoint %.1f" % (spot, mid))
    elif spot > 0 and selected_strike:
        add("Spot vs strike", 1 if spot > selected_strike else (-1 if spot < selected_strike else 0),
            "spot %.1f vs strike %s (no zones set)" % (spot, selected_strike))
    else:
        add("Spot vs zones", 0, "spot/zones unavailable")

    net = sum(v["vote"] for v in votes)
    total_weight = 8.0  # 2+2+1+1+2 maximum absolute vote
    label = "BULLISH" if net >= 2 else ("BEARISH" if net <= -2 else "NEUTRAL")
    confidence = min(95.0, 50.0 + 45.0 * abs(net) / total_weight)
    return {"label": label, "confidence_pct": round(confidence, 1),
            "net_vote": round(net, 2), "votes": votes}


# --- Phase 2 simple view helpers (display/state only, approximations) ---
_power_history = list()  # last 10 minute snapshots, in-memory only


def _sentiment(call_power, put_power):
    if call_power == 0 and put_power == 0:
        return "Neutral"
    if call_power < 0 and put_power > 0:
        return "Call Sellers Strong" if abs(call_power) >= put_power else "Put Buyers Strong"
    if call_power > 0 and put_power < 0:
        return "Put Sellers Strong" if abs(put_power) >= call_power else "Call Buyers Strong"
    if call_power >= 0 and put_power >= 0:
        return "Call Buyers Strong" if call_power >= put_power else "Put Buyers Strong"
    return "Call Sellers Strong" if abs(call_power) >= abs(put_power) else "Put Sellers Strong"

def _signed_delta(bars, leg):
    """Cumulative signed volume delta (OrderPrint-style, candle approx).

    Per 1-min candle: sign = +1 if close>open, -1 if close<open, else
    tick-rule vs previous close. Weight = 0.5 + 0.5*|body|/range, so a
    full-body candle counts full volume, a doji counts half. This is an
    approximation of tick OrderPrint (buy +, sell -); exact OptionStar
    Power also aggregates other strikes/weights, so compare sign,
    sentiment and direction of change, not exact magnitude/scale.
    """
    return _signed_delta_series(bars, leg)[-1] if bars else 0

def _signed_delta_series(bars, leg):
    """Cumulative signed-delta (CVD) value after each bar."""
    ok, hk, lk, ck, vk = (("co","ch","cl","cc","cv") if leg=="ce"
                          else ("po","ph","pl","pc","pv"))
    total = 0.0; prev_close = None; series = []
    for b in bars or []:
        o,c = float(b.get(ok,0) or 0), float(b.get(ck,0) or 0)
        h,l = float(b.get(hk,c) or c), float(b.get(lk,c) or c)
        vol = max(float(b.get(vk,0) or 0), 0.0)
        if c > o: sign = 1.0
        elif c < o: sign = -1.0
        elif prev_close is not None and c > prev_close: sign = 1.0
        elif prev_close is not None and c < prev_close: sign = -1.0
        else: sign = 0.0
        rng = max(h-l, 0.0)
        weight = 0.5 + 0.5*(abs(c-o)/rng if rng > 0 else 0.0)
        total += sign * weight * vol
        if c > 0: prev_close = c
        series.append(int(round(total)))
    return series or [0]

def _cvd_delta_series(bars, leg):
    """CVD series using standard candle-delta approximation.

    Per bar delta = volume * (close-open)/(high-low), clipped to
    [-volume, +volume]. A full-body candle counts full volume, a doji
    counts ~0 - unlike the old sign x (0.5..1.0) weight which assigned
    at least half of every candle to one side and inflated CVD hugely
    (30 Dec: ours PE +2.53Cr vs Dhan TradingCharts +6,59,945, and the
    zero-cross showed 11:56 vs Dhan ~11:05 because the morning negative
    pile was overstated). Tick CVD nets buy/sell inside the candle, so
    magnitude is still approx, but scale/cross timing are far closer.
    Power keeps the old signed-delta scale separately (OptionStar
    comparison); CVD and Power are no longer identical values.
    """
    ok, hk, lk, ck, vk = (("co","ch","cl","cc","cv") if leg=="ce"
                          else ("po","ph","pl","pc","pv"))
    total = 0.0; series = []
    for b in bars or []:
        o,c = float(b.get(ok,0) or 0), float(b.get(ck,0) or 0)
        h,l = float(b.get(hk,c) or c), float(b.get(lk,c) or c)
        vol = max(float(b.get(vk,0) or 0), 0.0)
        rng = h - l
        frac = ((c - o) / rng) if rng > 0 else 0.0
        frac = max(-1.0, min(1.0, frac))
        total += frac * vol
        series.append(int(round(total)))
    return series or [0]

def _cvd_signal_label(ce, pe):
    """Ramesh rule: CALL CVD below zero + PUT CVD above zero = BUY PUT;
    vice versa BUY CALL; both same side / zero = WAIT."""
    if ce < 0 and pe > 0: return "BUY PUT"
    if ce > 0 and pe < 0: return "BUY CALL"
    return "WAIT"

def compute_cvd(bars, tick=None, tick_ready=None):
    """CE/PE CVD (Cumulative Volume Delta), session cumulative.

    Standard candle delta volume*(close-open)/(high-low) (see
    _cvd_delta_series; Power keeps its own separate scale), shown
    as its own line so flow can be read directly: CVD rising = buyers
    aggressive in that leg, falling = sellers aggressive. 30 Dec
    TradingCharts check: PUT CVD turned positive/rising after 11:00
    while CALL CVD went negative, matching Put Buyers Strong Power.
    change_5 = CVD now minus CVD 5 bars ago (last-5-minute flow).
    Colour: green if CVD >= 0 else red. Approx vs tick CVD (candle
    sign/weight), selected strike only.
    """
    if not bars:
        return {"ce": 0, "pe": 0, "ce_change_5": 0, "pe_change_5": 0,
                "ce_colour": "red", "pe_colour": "red",
                "ce_trend": "FLAT", "pe_trend": "FLAT",
                "signal_label": "WAIT", "label_since": "", "method": "candle",
                "method_detail": "candle delta vol*(close-open)/(high-low), selected strike (approx vs tick CVD)"}
    out = {"method_detail": "candle delta vol*(close-open)/(high-low), selected strike (approx vs tick CVD)"}
    for leg in ("ce", "pe"):
        series = _cvd_delta_series(bars, leg)
        now = series[-1]
        ago = series[-6] if len(series) > 5 else 0
        change = now - ago
        out[leg] = now
        out[leg + "_change_5"] = change
        out[leg + "_colour"] = "green" if now >= 0 else "red"
        out[leg + "_trend"] = "RISING" if change > 0 else ("FALLING" if change < 0 else "FLAT")
    out["signal_label"] = _cvd_signal_label(out.get("ce",0), out.get("pe",0))
    # When did the current label start? Replay both series.
    ce_s, pe_s = _cvd_delta_series(bars,"ce"), _cvd_delta_series(bars,"pe")
    since = ""
    for i in range(len(ce_s)):
        if _cvd_signal_label(ce_s[i], pe_s[i]) == out["signal_label"]:
            if not since: since = str(bars[i].get("t","") or "")
        else:
            since = ""
    out["label_since"] = since if out["signal_label"] != "WAIT" else ""
    out["method"] = "candle"
    if tick:
        used = []
        for leg in ("ce","pe"):
            if tick_ready and tick_ready.get(leg):
                out[leg] = int(tick[leg].get("cvd",0))
                out[leg+"_colour"] = "green" if out[leg] >= 0 else "red"
                used.append(leg)
        if used:
            out["method"] = "tick" if len(used)==2 else "tick+candle"
            out["signal_label"] = _cvd_signal_label(out.get("ce",0), out.get("pe",0))
    return out

def compute_cvd_alert(bars):
    """Latest CE/PE CVD zero-cross, replayed deterministically from bars.

    Cross above: previous CVD < 0 and current CVD >= 0.
    Cross below: previous CVD > 0 and current CVD <= 0.
    The session-start move away from exactly 0 is NOT a cross (avoids a
    blinking alert every morning on the first candle). Returns the most
    recent cross across both legs as the active alert, plus each leg's
    own latest cross. The stable id (leg+direction+time+bar index) lets
    the UI keep the banner visible until dismissed or the next cross,
    without re-alerting on every poll.
    """
    empty = {"active": False, "id": "", "leg": "", "direction": "",
             "message": "", "time": "", "value": 0, "prev_value": 0,
             "ce": None, "pe": None}
    if not bars:
        return empty
    names = {"ce": "CALL", "pe": "PUT"}
    latest = {}
    for leg in ("ce", "pe"):
        series = _cvd_delta_series(bars, leg)
        for i in range(1, len(series)):
            prev, cur = series[i - 1], series[i]
            if prev < 0 <= cur:
                direction = "above"
            elif prev > 0 >= cur:
                direction = "below"
            else:
                continue
            t = str(bars[i].get("t", "") or "")
            icon = "🟢" if direction == "above" else "🔴"
            latest[leg] = {
                "leg": leg, "direction": direction, "time": t,
                "bar_index": i, "value": cur, "prev_value": prev,
                "id": f"{leg}-{direction}-{t}-{i}",
                "message": f"{icon} {names[leg]} CVD crossed {direction} ZERO"
                           + (f" · {t}" if t else ""),
            }
    if not latest:
        return empty
    # Most recent cross wins; if both legs cross on the same bar, the
    # later-processed (PE) is shown and both are kept in ce/pe fields.
    active = max(latest.values(), key=lambda a: a["bar_index"])
    out = dict(empty)
    out.update({"active": True, "id": active["id"], "leg": active["leg"],
                "direction": active["direction"], "message": active["message"],
                "time": active["time"], "value": active["value"],
                "prev_value": active["prev_value"],
                "ce": latest.get("ce"), "pe": latest.get("pe")})
    return out

def compute_retest_alert(legs, minute="", prev_legs=None):
    """POC/VWAP alert ONLY (Ramesh 31 Dec 13:13): POC is optional
    intimation, never an entry/START validation. Price below POC =
    discounted, entry allowed. Alert when LTP touches POC (within
    max(3 pts, 2%)) or crosses POC vs prev close; VWAP retest as before.
    CALL = green, PUT = red.
    Closest level (distance / band) wins the banner; all near levels
    are kept in `alerts`. No-spam: the id is stable inside each
    5-minute clock bucket for the same leg+kind+level (rounded), so a
    dismissed banner does not re-flash on every poll, and only a new
    5-minute bucket (or a different level) can alert again."""
    empty = {"active": False, "id": "", "leg": "", "kind": "",
             "level": 0.0, "ltp": 0.0, "distance_pts": 0.0,
             "distance_pct": 0.0, "threshold_pts": 0.0, "side": "",
             "colour": "", "message": "", "time": str(minute or ""),
             "alerts": list()}
    legs = legs or {}
    names = {"ce": "CALL", "pe": "PUT"}
    colours = {"ce": "green", "pe": "red"}
    icons = {"ce": "🟢", "pe": "🔴"}
    # 5-minute bucket from HH:MM (fallback: whole minute string).
    bucket = str(minute or "")
    try:
        _h, _m = str(minute).split(":")[:2]
        bucket = "%s:%02d" % (_h, (int(_m) // 5) * 5)
    except Exception:
        pass
    alerts = []
    for leg in ("ce", "pe"):
        ltp = float(legs.get(leg + "_last", 0) or 0)
        if ltp <= 0:
            continue
        for kind in ("poc", "vwap"):
            level = float(legs.get(leg + "_" + kind, 0) or 0)
            if level <= 0:
                continue
            threshold = max(3.0, level * 0.02)
            distance = abs(ltp - level)
            _prev = float((prev_legs or {}).get(leg + "_last", 0) or 0)
            crossed = bool(kind == "poc" and _prev > 0 and (_prev - level) * (ltp - level) < 0)
            if distance > threshold and not crossed:
                continue
            side = "above" if ltp >= level else "below"
            alerts.append({
                "leg": leg, "kind": kind.upper(),
                "level": round(level, 2), "ltp": round(ltp, 2),
                "distance_pts": round(distance, 2),
                "distance_pct": round(distance / level * 100.0, 2),
                "threshold_pts": round(threshold, 2),
                "side": side, "colour": colours[leg], "crossed": crossed,
                "touch": bool(distance <= threshold),
                "discounted": bool(kind == "poc" and ltp < level),
                "ratio": 0.0 if crossed else (distance / threshold if threshold else 1.0),
                "id": "%s-%s-%s-%d-%s" % (leg, kind, "cross" if crossed else side, round(level), bucket),
                "message": ("%s %s POC %.2f %s · LTP %.2f%s - alert only, entry allowed"
                            % (icons[leg], names[leg], level,
                               "CROSSED " + ("UP" if ltp > level else "DOWN") if crossed else "TOUCH",
                               ltp, " (discounted below POC)" if ltp < level else "")
                            if kind == "poc" else
                            "%s %s approaching %s %.2f retest · LTP %.2f (%.2f pts %s)"
                            % (icons[leg], names[leg], kind.upper(), level, ltp, distance, side)),
            })
    if not alerts:
        return empty
    alerts.sort(key=lambda a: a["ratio"])
    top = alerts[0]
    out = dict(empty)
    out.update({"active": True, "id": top["id"], "leg": top["leg"],
                "kind": top["kind"], "level": top["level"],
                "ltp": top["ltp"], "distance_pts": top["distance_pts"],
                "distance_pct": top["distance_pct"],
                "threshold_pts": top["threshold_pts"], "side": top["side"],
                "colour": top["colour"], "message": top["message"],
                "crossed": top.get("crossed", False), "touch": top.get("touch", False),
                "discounted": top.get("discounted", False),
                "alerts": alerts})
    return out

def compute_power(bars):
    """Live CE/PE Power = cumulative signed volume delta (approx).

    Replaces the old volume x distance-from-VWAP estimate. Scale note:
    units are signed traded quantity for the selected strike only;
    OptionStar values differ (likely multi-strike weighted), so use
    sign/sentiment/change. History (last 5 minutes, with % change) is
    attached in compute_phase1.
    """
    if not bars:
        return {"call_power": 0, "put_power": 0, "sentiment": "Neutral",
                "method": "signed candle volume delta, selected strike (approx)"}
    call_power = _signed_delta(bars, "ce")
    put_power = _signed_delta(bars, "pe")
    return {"call_power": call_power, "put_power": put_power,
            "sentiment": _sentiment(call_power, put_power),
            "method": "signed candle volume delta, selected strike (approx)"}

def _bar_delta(b, leg):
    """One-bar candle delta: volume*(close-open)/(high-low), clipped."""
    ok, hk, lk, ck, vk = (("co","ch","cl","cc","cv") if leg=="ce"
                          else ("po","ph","pl","pc","pv"))
    o,c = float(b.get(ok,0) or 0), float(b.get(ck,0) or 0)
    h,l = float(b.get(hk,c) or c), float(b.get(lk,c) or c)
    vol = max(float(b.get(vk,0) or 0), 0.0)
    rng = h - l
    frac = ((c - o) / rng) if rng > 0 else 0.0
    return max(-1.0, min(1.0, frac)) * vol

def compute_smi_series(bars):
    """SMI approx (Ramesh 30 Dec, OptionStar SMI bars).

    Per 1-min bar, leg delta = candle delta (see _bar_delta).
      bias = (CE delta - PE delta) / (|CE delta| + |PE delta|)  [-1..+1]
      bias_ema = EMA(bias, alpha=0.1, seeded 0)  (OptionStar
        "SMI Bias EMA %"). Slow EMA + bar threshold below stop the
        green/red every-minute flipping seen 30 Dec 15:15 (raw-bias
        bars) vs OptionStar stable green diamond morning.
      call_share raw = (max(CE d,0)+max(-PE d,0)) / (|CE d|+|PE d|) %
        -> CE aggressive buy + PE aggressive sell = Call 100% of
           straddle; vice versa Put 100%. Displayed call_share is
           EMA(alpha=0.1, seeded 50) of raw, put_share = 100 -
           call_share exactly (after rounding), so Call+Put=100
           always in state, header, label and tooltip. (30 Dec bug:
           UI `put_share || 50` turned a real 0% into 50%, showing
           impossible Call 100% / Put 50%.)
      bar_dir: +1 only if bias_ema >= +0.30, -1 only if <= -0.30,
        else 0 neutral (grey/no bar, like OptionStar filtered bars).
        Bars draw bias_ema, never raw bias.
      volume_multiple = straddle volume (CE+PE) vs avg of previous
        20 bars (needs >=3 previous bars, else 1.0).
      diamond = multiple >= 2.5 AND |bias| >= 0.50 AND bias_ema
        same sign with |bias_ema| >= 0.30 (no diamond against the
        stable trend on one noisy minute).
        Green diamond (bias>0) = CALL boom bar, red = PUT boom bar
        (30 Dec: 09:25 green diamonds Call 100%; 13:06 red 3.5x/2.5x
        Put 100%, PE footprint delta +109K, price boomed; 13:08-13:10
        no bars/diamond when delta neutral/negative, 13:12 neutral
        filtered = no diamond despite Put bias).
    Candle approx, not tick footprint; validate live vs OptionStar.
    """
    series = []; vols = []; ema = 0.0; share_ema = 50.0
    streak_dir = 0; streak = 0; persistent_dir = 0
    for b in bars or []:
        ce_d = _bar_delta(b, "ce"); pe_d = _bar_delta(b, "pe")
        denom = abs(ce_d) + abs(pe_d)
        bias = ((ce_d - pe_d) / denom) if denom > 0 else 0.0
        ema = 0.1 * bias + 0.9 * ema
        raw_call_share = ((max(ce_d,0.0) + max(-pe_d,0.0)) / denom * 100.0) if denom > 0 else 50.0
        share_ema = 0.1 * raw_call_share + 0.9 * share_ema
        call_share = round(max(0.0, min(100.0, share_ema)), 1)
        put_share = round(100.0 - call_share, 1)  # sum exactly 100
        bar_dir = 1 if ema >= 0.30 else (-1 if ema <= -0.30 else 0)
        if bar_dir:
            persistent_dir = bar_dir  # neutral minutes keep last dir
        vol = max(float(b.get("cv",0) or 0),0.0) + max(float(b.get("pv",0) or 0),0.0)
        prev = vols[-20:]
        multiple = (vol / (sum(prev)/len(prev))) if len(prev) >= 3 and sum(prev) > 0 else 1.0
        diamond = bool(multiple >= 2.5 and abs(bias) >= 0.50
                       and abs(ema) >= 0.30 and (bias > 0) == (ema > 0))
        diamond_dir = (1 if ema > 0 else -1) if diamond else 0
        # Streak with persistence/hysteresis: enter at share >=90,
        # keep counting while same bar_dir persists (share >=70),
        # reset only on opposite bar_dir or share collapsing <60.
        # One neutral/noisy minute no longer kills the streak.
        if streak_dir == 1 and bar_dir == 1 and call_share >= 70.0:
            streak += 1
        elif streak_dir == -1 and bar_dir == -1 and put_share >= 70.0:
            streak += 1
        elif bar_dir == 1 and raw_call_share >= 90.0:
            streak_dir = 1; streak = 1
        elif bar_dir == -1 and (100.0 - raw_call_share) >= 90.0:
            streak_dir = -1; streak = 1
        elif bar_dir and streak_dir and bar_dir != streak_dir:
            streak_dir = 0; streak = 0
        elif streak_dir == 1 and call_share < 60.0:
            streak_dir = 0; streak = 0
        elif streak_dir == -1 and put_share < 60.0:
            streak_dir = 0; streak = 0
        series.append({
            "t": str(b.get("t","") or ""),
            "bias": round(bias,3), "bias_ema": round(ema,3),
            "bias_pct": int(round(ema*100.0)),
            "call_share": call_share, "put_share": put_share,
            "call_share_raw": round(raw_call_share,1),
            "bar_dir": bar_dir, "bar_value": round(ema,3) if bar_dir else 0.0,
            "persistent_dir": persistent_dir,
            "volume": int(round(vol)), "volume_multiple": round(multiple,2),
            "ce_delta": int(round(ce_d)), "pe_delta": int(round(pe_d)),
            "diamond": diamond, "diamond_dir": diamond_dir,
            "streak_dir": streak_dir, "streak": streak,
        })
        vols.append(vol)
    return series

def _smi_recent_diamond(series, idx=None, window=15):
    """Most recent diamond within `window` bars ending at idx.
    Returns (dir, age_bars, point); age 0 = diamond on this bar."""
    if not series:
        return 0, None, None
    if idx is None:
        idx = len(series) - 1
    for age in range(0, window):
        j = idx - age
        if j < 0:
            break
        if series[j].get("diamond_dir"):
            return series[j]["diamond_dir"], age, series[j]
    return 0, None, None

def _smi_strong_dir(point, recent_dir, sentiment,
                    ce_last, ce_poc, ce_vwap, pe_last, pe_poc, pe_vwap):
    """STRONG buy check (all must agree, Ramesh 30 Dec):
    CE: green diamond (recent) + Call share >=70% + bias EMA >= +30%
        + Power Call Buyers Strong + CE above POC and VWAP.
    PE: red diamond (recent) + Put share >=70% + bias EMA <= -30%
        + Power Put Buyers Strong + PE above POC and VWAP."""
    if not point:
        return 0
    if (recent_dir == 1 and point.get("bias_ema",0) >= 0.30
            and point.get("call_share",0) >= 70.0
            and sentiment == "Call Buyers Strong"
            and ce_poc > 0 and ce_vwap > 0
            and ce_last >= ce_poc and ce_last > ce_vwap):  # >= POC: boom-bar volume can pull POC up to LTP itself
        return 1
    if (recent_dir == -1 and point.get("bias_ema",0) <= -0.30
            and point.get("put_share",0) >= 70.0
            and sentiment == "Put Buyers Strong"
            and pe_poc > 0 and pe_vwap > 0
            and pe_last >= pe_poc and pe_last > pe_vwap):
        return -1
    return 0

def compute_smi(bars, legs=None, power=None):
    """Current SMI + full bar series for the SMI bars chart.
    Strong label uses recent diamond (<=15 bars) so it does not
    flicker off the minute after the spike bar while bias/share/
    Power/POC-VWAP still agree; entry in evaluate uses fresh
    diamond on the entry bar only."""
    empty = {"value": 0.0, "bias": 0.0, "bias_ema": 0.0, "bias_pct": 0,
             "call_share": 50.0, "put_share": 50.0, "volume_multiple": 1.0,
             "diamond": False, "diamond_dir": 0, "recent_diamond_dir": 0,
             "diamond_age": None, "diamond_time": "", "diamond_multiple": 0.0,
             "strong_dir": 0, "label": "WAIT", "hold_dir": 0,
             "bar_dir": 0, "persistent_dir": 0,
             "streak_dir": 0, "streak": 0, "series": list(),
             "method": "candle delta bias EMA alpha0.1, smoothed share Call+Put=100, bar |EMA|>=30%, vol vs 20-bar avg (approx)"}
    if not bars:
        return empty
    series = compute_smi_series(bars)
    last = series[-1]
    recent_dir, age, dpoint = _smi_recent_diamond(series)
    legs = legs or {}
    ce_last = float(legs.get("ce_last", bars[-1].get("cc",0)) or 0)
    pe_last = float(legs.get("pe_last", bars[-1].get("pc",0)) or 0)
    ce_vwap = float(legs.get("ce_vwap",0) or 0); ce_poc = float(legs.get("ce_poc",0) or 0)
    pe_vwap = float(legs.get("pe_vwap",0) or 0); pe_poc = float(legs.get("pe_poc",0) or 0)
    if not (ce_vwap and ce_poc):
        ce_vwap, ce_poc = _leg_vwap_poc(bars, "ce")
    if not (pe_vwap and pe_poc):
        pe_vwap, pe_poc = _leg_vwap_poc(bars, "pe")
    sentiment = (power or {}).get("sentiment") or _sentiment(
        _signed_delta(bars,"ce"), _signed_delta(bars,"pe"))
    strong = _smi_strong_dir(last, recent_dir, sentiment,
                             ce_last, ce_poc, ce_vwap, pe_last, pe_poc, pe_vwap)
    out = dict(empty)
    out.update({
        "value": last["bias_ema"], "bias": last["bias"],
        "bias_ema": last["bias_ema"], "bias_pct": last["bias_pct"],
        "call_share": last["call_share"], "put_share": last["put_share"],
        "volume_multiple": last["volume_multiple"],
        "diamond": last["diamond"], "diamond_dir": last["diamond_dir"],
        "recent_diamond_dir": recent_dir, "diamond_age": age,
        "diamond_time": dpoint["t"] if dpoint else "",
        "diamond_multiple": dpoint["volume_multiple"] if dpoint else 0.0,
        "strong_dir": strong, "hold_dir": strong,
        "bar_dir": last["bar_dir"], "persistent_dir": last["persistent_dir"],
        "label": "STRONG CE BUY" if strong == 1 else ("STRONG PE BUY" if strong == -1 else "WAIT"),
        "streak_dir": last["streak_dir"], "streak": last["streak"],
        "series": series,
    })
    return out

def compute_str_zero(bars):
    """MultiTrend from STR oscillator vs ZERO (Ramesh correction 30 Dec).

    Oscillator per bar = smoothed[(CE-PE momentum) + straddle deviation]:
      mom = ((cc-ce_vwap_run)/ce_vwap - (pc-pe_vwap_run)/pe_vwap) * 100
      dev = ((cc-pc) - running mean(cc-pc)) / max(straddle,1) * 100
      raw = mom + dev, EMA-smoothed alpha=0.35.
    Label: value > +0.5 BULLISH, < -0.5 BEARISH, else WAIT (near zero).
    Confirmation (3 consecutive minutes) applied in compute_phase1.
    """
    if not bars:
        return {"value": 0.0, "label": "WAIT", "raw_label": "WAIT", "series": list()}
    sum_ce_pv=sum_ce_v=sum_pe_pv=sum_pe_v=0.0
    diffs=list(); series=list(); ema=None
    for b in bars:
        cc,pc=float(b.get("cc",0) or 0),float(b.get("pc",0) or 0)
        cv=max(float(b.get("cv",1) or 1),1.0); pv=max(float(b.get("pv",1) or 1),1.0)
        ce_typ=(float(b.get("ch",cc) or cc)+float(b.get("cl",cc) or cc)+cc)/3.0
        pe_typ=(float(b.get("ph",pc) or pc)+float(b.get("pl",pc) or pc)+pc)/3.0
        sum_ce_pv+=ce_typ*cv; sum_ce_v+=cv; sum_pe_pv+=pe_typ*pv; sum_pe_v+=pv
        ce_vw=sum_ce_pv/sum_ce_v if sum_ce_v else cc
        pe_vw=sum_pe_pv/sum_pe_v if sum_pe_v else pc
        mom=(((cc-ce_vw)/ce_vw if ce_vw>0 else 0)-((pc-pe_vw)/pe_vw if pe_vw>0 else 0))*100.0
        diff=cc-pc; diffs.append(diff)
        dev=(diff-sum(diffs)/len(diffs))/max(cc+pc,1.0)*100.0
        raw=mom+dev
        ema=raw if ema is None else 0.35*raw+0.65*ema
        series.append({"t":str(b.get("t","")),"value":round(ema,3)})
    value=series[-1]["value"] if series else 0.0
    label="BULLISH" if value>0.5 else ("BEARISH" if value<-0.5 else "WAIT")
    return {"value":value,"label":label,"raw_label":label,"series":series[-30:]}

def compute_msv(bars, strike_map, selected_strike, step, spot, multitrend, poc_map=None):
    """Market Trend from MSV strike table Sellers SL colour/value (approx).

    Exact OptionStar Sellers SL formula is unknown and neighbour strikes
    have no candles in this app, so: selected-strike Sellers SL anchor =
    average of leg POC and leg VWAP; neighbour SL = anchor scaled by
    sqrt(neighbour LTP / selected LTP). Colour: green/up if LTP >= SL,
    red/down if LTP < SL. Score per leg = sum over strikes of
    (LTP-SL)/SL (distance) + 0.25 per green row. Market Trend BULLISH
    if CE score exceeds PE score by >0.15, BEARISH if PE exceeds CE by
    >0.15, else NEUTRAL/MIXED. Fields per row: strike, ce_ltp, pe_ltp,
    ce_sellers_sl, pe_sellers_sl, ce_colour, pe_colour, ce_arrow,
    pe_arrow, ce_dots/pe_dots (3), meter, selected.
    """
    rows=list(); ce_score=pe_score=0.0
    if not bars or not selected_strike:
        return {"label":"NEUTRAL","raw_label":"NEUTRAL","confidence_pct":50.0,
                "ce_score":0.0,"pe_score":0.0,"rows":rows,
                "note":"MSV approx: Sellers SL = POC/VWAP anchor scaled to neighbours"}
    ce_vwap,ce_poc=_leg_vwap_poc(bars,"ce"); pe_vwap,pe_poc=_leg_vwap_poc(bars,"pe")
    if poc_map:
        ce_poc=float(poc_map.get("ce") or ce_poc); pe_poc=float(poc_map.get("pe") or pe_poc)
    ce_anchor=(ce_poc+ce_vwap)/2.0 if ce_poc and ce_vwap else (ce_poc or ce_vwap)
    pe_anchor=(pe_poc+pe_vwap)/2.0 if pe_poc and pe_vwap else (pe_poc or pe_vwap)
    ce_sel=float(bars[-1].get("cc",0) or 0); pe_sel=float(bars[-1].get("pc",0) or 0)
    strikes=[]
    if strike_map and step:
        for off in (-2,-1,0,1,2):
            st=int(selected_strike)+off*int(step)
            if str(st) in strike_map: strikes.append(st)
    if not strikes: strikes=[int(selected_strike)]
    for st in strikes:
        legs=(strike_map or {}).get(str(st),{})
        ce_ltp=ce_sel if st==int(selected_strike) else float(legs.get("ce_ltp",0) or 0)
        pe_ltp=pe_sel if st==int(selected_strike) else float(legs.get("pe_ltp",0) or 0)
        ce_sl=ce_anchor*math.sqrt(ce_ltp/ce_sel) if ce_anchor>0 and ce_sel>0 and ce_ltp>0 else ce_anchor
        pe_sl=pe_anchor*math.sqrt(pe_ltp/pe_sel) if pe_anchor>0 and pe_sel>0 and pe_ltp>0 else pe_anchor
        ce_dist=(ce_ltp-ce_sl)/ce_sl if ce_sl>0 else 0.0
        pe_dist=(pe_ltp-pe_sl)/pe_sl if pe_sl>0 else 0.0
        ce_green=ce_ltp>=ce_sl>0; pe_green=pe_ltp>=pe_sl>0
        ce_open=float(bars[0].get("co",0) or 0) if st==int(selected_strike) else float(legs.get("ce_open",0) or 0)
        pe_open=float(bars[0].get("po",0) or 0) if st==int(selected_strike) else float(legs.get("pe_open",0) or 0)
        _w=3.0 if st==int(selected_strike) else (1.0 if abs(st-int(selected_strike))==int(step or 50) else 0.5)
        ce_score+=_w*(ce_dist+(0.25 if ce_green else -0.25))
        pe_score+=_w*(pe_dist+(0.25 if pe_green else -0.25))
        rows.append({"strike":st,"ce_ltp":round(ce_ltp,2),"pe_ltp":round(pe_ltp,2),
            "ce_sellers_sl":round(ce_sl,2),"pe_sellers_sl":round(pe_sl,2),
            "ce_colour":"green" if ce_green else "red","pe_colour":"green" if pe_green else "red",
            "ce_arrow":"▲" if ce_green else "▼","pe_arrow":"▲" if pe_green else "▼",
            "ce_open":round(ce_open,2),"pe_open":round(pe_open,2),
            "ce_ltp_colour":("green" if ce_open>ce_ltp else "red") if ce_open else ("green" if ce_green else "red"),
            "pe_ltp_colour":("green" if pe_open>pe_ltp else "red") if pe_open else ("green" if pe_green else "red"),
            "ce_arrow_vs_open":("▼" if ce_open>ce_ltp else "▲") if ce_open else ("▲" if ce_green else "▼"),
            "pe_arrow_vs_open":("▼" if pe_open>pe_ltp else "▲") if pe_open else ("▲" if pe_green else "▼"),
            "ce_dots":"GGG" if ce_green else "RRR","pe_dots":"GGG" if pe_green else "RRR",
            "meter":round(abs(ce_ltp-pe_ltp),2),"selected":st==int(selected_strike)})
    diff=ce_score-pe_score
    label="BULLISH" if diff>0.15 else ("BEARISH" if diff<-0.15 else "NEUTRAL")
    conf=min(95.0,50.0+45.0*min(abs(diff)/2.0,1.0))
    return {"label":label,"raw_label":label,"confidence_pct":round(conf,1),
            "ce_score":round(ce_score,3),"pe_score":round(pe_score,3),"rows":rows,
            "note":"MSV approx: Sellers SL = POC/VWAP anchor scaled to neighbours"}

# Stable confirmation + POC history (in-memory, reset on restart/strike change)
_confirm={"key":"","multi":{"label":"WAIT","pending":"","count":0,"minute":"","init":False},
          "market":{"label":"NEUTRAL","pending":"","count":0,"minute":"","init":False}}
_poc_history=list()
def _confirmed(kind, raw_label, minute, key, force=False):
    """Flip after 2 consecutive minutes (was 3: 31 Dec label lag vs
    OptionStar), or immediately when force=True (very strong raw)."""
    if _confirm["key"]!=key:
        _confirm["key"]=key
        _confirm["multi"]={"label":"WAIT","pending":"","count":0,"minute":"","init":False}
        _confirm["market"]={"label":"NEUTRAL","pending":"","count":0,"minute":"","init":False}
        del _poc_history[:]; del _power_history[:]
    c=_confirm[kind]
    if c["minute"]==minute:
        return c["label"],c["pending"],c["count"]
    c["minute"]=minute
    if not c.get("init"):
        c["init"]=True; c["label"]=raw_label; c["pending"]=""; c["count"]=0
        return c["label"],c["pending"],c["count"]
    if force and raw_label!=c["label"]:
        c["label"]=raw_label; c["pending"]=""; c["count"]=0
    elif raw_label==c["label"]:
        c["pending"]=""; c["count"]=0
    elif raw_label==c["pending"]:
        c["count"]+=1
        if c["count"]>=2:
            c["label"]=raw_label; c["pending"]=""; c["count"]=0
    else:
        # first observation of a session adopts immediately (no prior label to protect)
        if c["label"] in ("WAIT","NEUTRAL") and not c["pending"] and minute:
            # still require confirmation unless this is the very first minute seen
            pass
        c["pending"]=raw_label; c["count"]=1
    return c["label"],c["pending"],c["count"]

def compute_strike_table(bars, strike_map, selected_strike, step, spot,
                         multitrend):
    """Simple 5-strike table (+/-2 steps) for the Phase 2 UI.

    Neighbour strikes have only LTP snapshots (no candles), so their
    2 trend dots inherit the selected strike's trend colour - OptionStar
    samples show uniform CE/PE trend across strikes. Parity lean is
    still included per row for reference.
    Selected strike dots come from its real 5 checks (>=3 green -> GG).
    Meter = abs(CE LTP - PE LTP) (validated 29 Dec: |0.05-221.95|=221.90). Falls back to selected strike only when
    strike_map has no LTPs.
    """
    rows = list()
    lean_by_strike = {r["strike"]: r for r in (multitrend or {}).get("strike_rows", list())}
    if strike_map and selected_strike and step:
        for offset in (-2, -1, 0, 1, 2):
            strike = int(selected_strike) + offset * int(step)
            legs = strike_map.get(str(strike))
            if not legs:
                continue
            ce_ltp = float(legs.get("ce_ltp", 0.0) or 0.0)
            pe_ltp = float(legs.get("pe_ltp", 0.0) or 0.0)
            lean = lean_by_strike.get(strike, {}).get("lean", "FLAT")
            if offset == 0 and bars:
                ce_dots = "GG" if (multitrend or {}).get("ce_green", 0) >= 3 else "RR"
                pe_dots = "GG" if (multitrend or {}).get("pe_green", 0) >= 3 else "RR"
                ce_ltp = ce_ltp or float(bars[-1].get("cc", 0.0) or 0.0)
                pe_ltp = pe_ltp or float(bars[-1].get("pc", 0.0) or 0.0)
            else:
                # Neighbours have no candles; OptionStar samples show the
                # same CE/PE trend colour across strikes, so inherit the
                # selected strike's trend (parity lean kept in row data).
                ce_dots = "GG" if (multitrend or {}).get("ce_green", 0) >= 3 else "RR"
                pe_dots = "GG" if (multitrend or {}).get("pe_green", 0) >= 3 else "RR"
            rows.append({"strike": strike, "ce_ltp": round(ce_ltp, 2),
                         "pe_ltp": round(pe_ltp, 2), "ce_dots": ce_dots,
                         "pe_dots": pe_dots, "lean": lean,
                         "selected": offset == 0,
                         "meter": round(abs(ce_ltp - pe_ltp), 2)})
    if not rows and selected_strike and bars:
        strike = int(selected_strike)
        rows.append({"strike": strike,
                     "ce_ltp": round(float(bars[-1].get("cc", 0.0) or 0.0), 2),
                     "pe_ltp": round(float(bars[-1].get("pc", 0.0) or 0.0), 2),
                     "ce_dots": "GG" if (multitrend or {}).get("ce_green", 0) >= 3 else "RR",
                     "pe_dots": "GG" if (multitrend or {}).get("pe_green", 0) >= 3 else "RR",
                     "lean": "FLAT", "selected": True,
                     "meter": round(abs(float(bars[-1].get("cc", 0.0) or 0.0) - float(bars[-1].get("pc", 0.0) or 0.0)), 2)})
    return rows



def compute_dex(bars, top_n=8):
    """DEX Profile approx: session volume-by-price per leg.

    Uses the same price-level distribution as POC
    (_volume_profile_bins: volume spread across each candle's
    low-high range, weighted toward close/typical), top_n bins by
    volume, sorted by price descending. pct = share of leg total.
    net = CE total vol - PE total vol (approx dominance).
    """
    out = {"ce": list(), "pe": list(), "ce_poc": 0.0, "pe_poc": 0.0,
           "ce_total_vol": 0, "pe_total_vol": 0, "net": 0}
    if not bars:
        return out
    for leg in ("ce", "pe"):
        dex_poc, bins, total = _developing_poc(bars, leg)
        top = sorted(bins.items(), key=lambda kv: kv[1], reverse=True)[:top_n]
        rows = [{"price": round(px, 2), "volume": int(round(vol)),
                 "pct": round(100.0 * vol / total, 1) if total > 0 else 0.0}
                for px, vol in sorted(top, key=lambda kv: kv[0], reverse=True)]
        out[leg] = rows
        out[leg + "_poc"] = round(dex_poc, 2)
        out[leg + "_total_vol"] = int(round(total))
    out["net"] = out["ce_total_vol"] - out["pe_total_vol"]
    return out


def compute_dom(bars, window=15):
    """DOM approx from last `window` 1-min candles (no depth feed used).

    Dhan quote depth is not extracted/stored by this app (quote_data is
    only read for last_price), and no new API calls are added, so this
    splits recent candle volume by direction: close>open -> buy volume,
    close<open -> sell volume, flat -> half/half. Approx only.
    """
    out = {"label": "DOM (approx, 15m candle volume split)",
           "ce_buy_vol": 0, "ce_sell_vol": 0, "pe_buy_vol": 0,
           "pe_sell_vol": 0, "ce_net": 0, "pe_net": 0, "bars": 0}
    recent = (bars or [])[-window:]
    out["bars"] = len(recent)
    for leg, ok, ck, vk in (("ce", "co", "cc", "cv"), ("pe", "po", "pc", "pv")):
        buy = sell = 0.0
        for b in recent:
            vol = max(float(b.get(vk, 0) or 0), 0.0)
            o, c = float(b.get(ok, 0.0) or 0.0), float(b.get(ck, 0.0) or 0.0)
            if c > o:
                buy += vol
            elif c < o:
                sell += vol
            else:
                buy += vol / 2.0
                sell += vol / 2.0
        out[leg + "_buy_vol"] = int(round(buy))
        out[leg + "_sell_vol"] = int(round(sell))
        out[leg + "_net"] = int(round(buy - sell))
    return out



_cpr_cache = {}  # (index, date) -> {"prev": (h,l,c), "source": str, "tried_at": epoch}
def compute_cpr(prev_high=0.0, prev_low=0.0, prev_close=0.0, spot=0.0, source="manual"):
    """CPR (Central Pivot Range) from previous day index OHLC.
    Pivot=(H+L+C)/3, BC=(H+L)/2, TC=2*Pivot-BC.
    Wide CPR = range-bound day -> SCALPING only (buy support/sell
    resistance, small target, tight SL, no trend hold).
    Narrow CPR = trending day -> TRENDING (breakout entry, hold
    with trail SL). Price inside CPR = WAIT, no trade.
    Above CPR bullish (buy CE on dip to TC), below bearish
    (buy PE on rise to BC). Display/mode only for now."""
    h,l,c,sp = float(prev_high or 0),float(prev_low or 0),float(prev_close or 0),float(spot or 0)
    base = {"pivot":0.0,"bc":0.0,"tc":0.0,"top":0.0,"bottom":0.0,"width":0.0,
            "width_pct":0.0,"width_class":"NO DATA","position":"UNKNOWN",
            "mode":"WAIT","bias":"WAIT","source":"none",
            "prev_high":round(h,2),"prev_low":round(l,2),"prev_close":round(c,2),
            "spot":round(sp,2),"r1":0.0,"s1":0.0,
            "entry_rule":"Enter prev day High/Low/Close below CPR box, or wait for auto data",
            "exit_rule":"No CPR trade"}
    if not (h>0 and l>0 and c>0 and h>=l):
        return base
    pivot=(h+l+c)/3.0; bc=(h+l)/2.0; tc=2.0*pivot-bc
    top,bottom=max(bc,tc),min(bc,tc); width=abs(tc-bc)
    width_pct=width/pivot*100.0 if pivot else 0.0
    width_class="NARROW" if width_pct<=0.10 else ("WIDE" if width_pct>=0.25 else "NORMAL")
    if sp<=0: position="UNKNOWN"
    elif sp>top: position="ABOVE"
    elif sp<bottom: position="BELOW"
    else: position="INSIDE"
    if position in ("INSIDE","UNKNOWN"):
        mode="WAIT"
        entry="WAIT inside CPR - no trade. Entry only after price accepts above TC (CE) or below BC (PE)"
        exitr="No trade inside CPR"
    elif width_class=="WIDE":
        mode="SCALPING"
        entry=("Wide CPR range day: scalp only. " +
               ("Buy CE near TC/support, sell near resistance" if position=="ABOVE"
                else "Buy PE near BC/resistance, sell near support"))
        exitr="Small target, tight SL, book fast - do NOT hold for trend"
    else:
        mode="TRENDING"
        entry=("Narrow CPR trend day: " +
               ("buy CE on dip to TC / breakout hold above TC" if position=="ABOVE"
                else "buy PE on rise to BC / breakdown hold below BC"))
        exitr="Hold with trail SL; exit if price closes back inside CPR"
    base.update({"pivot":round(pivot,2),"bc":round(bc,2),"tc":round(tc,2),
        "top":round(top,2),"bottom":round(bottom,2),"width":round(width,2),
        "width_pct":round(width_pct,3),"width_class":width_class,
        "position":position,"mode":mode,
        "bias":"BULLISH" if position=="ABOVE" else ("BEARISH" if position=="BELOW" else "WAIT"),
        "source":source,"entry_rule":entry,"exit_rule":exitr,
        "r1":round(2*pivot-l,2),"s1":round(2*pivot-h,2)})
    return base

def _fetch_prev_day_ohlc(api, idx, cfg):
    """Previous trading day index H/L/C via Dhan historical daily
    (cached once per index/day; manual inputs override in refresh).
    Returns (h,l,c,source) or None. Never raises."""
    today=datetime.now(IST).strftime("%Y-%m-%d")
    key=(idx,today); hit=_cpr_cache.get(key)
    if hit and hit.get("prev"):
        return hit["prev"]+("auto",)
    if hit and time.time()-hit.get("tried_at",0)<3600:
        return None
    _cpr_cache[key]={"prev":None,"tried_at":time.time()}
    try:
        fn=getattr(api,"historical_daily_data",None)
        if not fn: return None
        frm=(datetime.now(IST)-timedelta(days=10)).strftime("%Y-%m-%d")
        raw=fn(str(cfg["spot_id"]),cfg["idx_exch"],"INDEX",frm,today)
        data=raw.get("data",{}) if isinstance(raw,dict) else {}
        if isinstance(data,dict):
            highs, lows, closes = data.get("high") or [], data.get("low") or [], data.get("close") or []
            stamps = data.get("timestamp") or []
            rows=[]
            for i in range(min(len(highs),len(lows),len(closes))):
                d=datetime.fromtimestamp(stamps[i],tz=IST).strftime("%Y-%m-%d") if i<len(stamps) else ""
                if d and d<today:
                    rows.append((float(highs[i]),float(lows[i]),float(closes[i])))
            if rows:
                _cpr_cache[key]={"prev":rows[-1],"tried_at":time.time()}
                return rows[-1]+("auto",)
    except Exception:
        pass
    return None


# --- Ramesh SIMPLE RULE (31 Dec 13:23): buy = 2 conditions only ----------
# 1) Price chart: chosen leg price crossed above other leg (cross state,
#    fresh cross or held).
# 2) TS chart: TS leg > 0. Continue dot (TS>0 streak >=3) is OPTIONAL
#    confirmation only, NOT required.
# STR: OPTIONAL/display only, NOT a gate - STR can cross very late,
#    by then price has already moved (Ramesh 31 Dec 13:23).
# GammaScalper: REMOVED from entry AND exit (exit is % based already);
#    gamma value still computed/shown on chart for observation only.
# POC/VWAP: alert/display only, never a gate (below POC = discounted).
# Exit % only: Target % configurable (default 10%; range-bound or 2nd+
# trade default 5%), SL % configurable (default 8%): entry x
# (1 - sl_pct/100). No swing/gamma exit. EOD force-exit after entry_until.
# TREND CAPTURE (31 Dec 13:56, Ramesh): trail_mode=trend (default) ->
# EVERY trade (range-bound and 2nd+ too) trails: main Target % is
# trail ACTIVATION, not exit; SL then steps up trail_step_pct
# (default 5%) behind peak (peak +10% -> SL +5%, +15% -> +10%, ...);
# exit on trail SL hit, held TS cross down through 0, or held price
# cross back below other leg. Range/2nd % applies ONLY in
# trail_mode=fixed (old behaviour). (31 Dec 14:50 fix: range/2nd
# trades were silently fixed-exit in Trend mode - TARGET 0.5% exit
# with Trail=Trend.) Target 0 is allowed manually: Trend+0 = trail
# active immediately from entry; Fixed+0 = no target exit (manual).
def _simple_cfg(cfg=None):
    """Sanitised simple-rule % config; defaults 10 / 5 / 8."""
    src = cfg if isinstance(cfg, dict) else state.get("simple_config", {})
    def _pct(key, default, lo, hi):
        try: v = float(src.get(key, default))
        except Exception: v = default
        if v != v or v in (float("inf"), float("-inf")): v = default
        return round(max(lo, min(hi, v)), 2)
    def _int(key, default, lo, hi):
        try: v=int(float(src.get(key, default)))
        except Exception: v=default
        return max(lo, min(hi, v))
    _eu=str(src.get("entry_until","15:15") or "15:15")
    try:
        _h,_m=int(_eu[:2]),int(_eu[3:5]); assert 9<=_h<=15 and 0<=_m<=59 and (_h*60+_m)<=15*60+29
        _eu=f"{_h:02d}:{_m:02d}"
    except Exception: _eu="15:15"
    _tm=str(src.get("trail_mode","trend") or "trend").strip().lower()
    if _tm not in ("trend","fixed"): _tm="trend"
    return {"target_pct": _pct("target_pct", 10.0, 0.0, 50.0),
            "target_pct_small": _pct("target_pct_small", 5.0, 0.0, 50.0),
            "sl_pct": _pct("sl_pct", 8.0, 0.5, 30.0),
            "trail_mode": _tm,
            "trail_step_pct": _pct("trail_step_pct", 5.0, 1.0, 20.0),
            "max_trades_history": _int("max_trades_history",0,0,100),
            "max_trades_live": _int("max_trades_live",3,0,100),
            "entry_until": _eu}
def _next_target_pct(cfg, range_bound=False, trades_done=0):
    """Target % for next trade. Trend mode: main Target % always
    (trail activation, range/2nd ignored). Fixed mode: Range/2nd %
    for range-bound or 2nd+ trade, else main Target %. 0 allowed."""
    if cfg.get("trail_mode")=="trend": return cfg["target_pct"]
    return cfg["target_pct_small"] if (range_bound or int(trades_done or 0)>=1) else cfg["target_pct"]
def _manual_poc(src=None):
    """Sanitised manual POC override {ce,pe}; 0/invalid = auto leg."""
    src = src if isinstance(src, dict) else state.get("manual_poc", {})
    def _px(key):
        try: v = float(src.get(key, 0) or 0)
        except Exception: v = 0.0
        if v != v or v in (float("inf"), float("-inf")) or v <= 0: return 0.0
        return round(min(v, 100000.0), 2)
    return {"ce": _px("ce"), "pe": _px("pe")}
def _manual_poc_key(index=None, strike=None, exp=None):
    return f"{datetime.now(IST).strftime('%Y-%m-%d')}|{index or state.get('index','')}|{int(strike or state.get('selected_strike',0) or 0)}|{exp if exp is not None else state.get('selected_exp','')}"
def _manual_poc_save_current():
    """Persist current manual POC under its strike key (same day)."""
    mp=_manual_poc(state.get("manual_poc"))
    store=state.setdefault("manual_poc_store",{})
    # prune other days
    today=datetime.now(IST).strftime('%Y-%m-%d')
    for k in list(store):
        if not k.startswith(today+"|"): del store[k]
    if mp["ce"]>0 or mp["pe"]>0:
        store[_manual_poc_key()]=mp
    return mp
def _manual_poc_restore(index=None, strike=None, exp=None):
    """Restore saved manual POC for a strike (switch back / restart
    re-post); zero only if never saved for that strike today."""
    store=state.setdefault("manual_poc_store",{})
    mp=_manual_poc(store.get(_manual_poc_key(index,strike,exp),{}))
    state["manual_poc"]=mp
    return mp
def _poc_guard(manual_poc=None):
    """POC OPTIONAL, alert only (Ramesh 31 Dec 13:13): manual POC
    missing/stale/zero never blocks START, signal or trade. Price
    below POC = discounted, entry allowed; POC only intimates on
    touch/cross (retest_alert). Kept for API compatibility; ok=True
    always. Wrong-strike parity guard remains separate."""
    mp=_manual_poc(manual_poc)
    missing=[leg for leg in ("ce","pe") if mp[leg]<=0]
    return {"ok": True, "missing": missing, "manual_poc": mp, "reason": "",
            "optional": True, "alert_only": True}
def _parity_guard(ce_px, pe_px, spot, strike, step=0):
    """Put-call parity identity check: (CE-PE) ~= (spot-strike).
    Data from a neighbouring strike is offset by ~one step
    (Nifty 50 / Sensex 100), so |residual| > 0.75 step = wrong
    strike/expiry data -> hard block trades/orders. Smaller
    residual = warning only (basis / stale quote)."""
    try: ce_px,pe_px,spot,strike,step=float(ce_px or 0),float(pe_px or 0),float(spot or 0),float(strike or 0),float(step or 0)
    except Exception: ce_px=pe_px=spot=strike=step=0.0
    if not (ce_px>0 and pe_px>0 and spot>0 and strike>0):
        return {"ok": True, "blocked": False, "parity_residual": 0.0, "threshold": 0.0, "warning": ""}
    residual=round((ce_px-pe_px)-(spot-strike),2)
    hard=max(0.75*step, 20.0) if step else max(20.0,0.08*max(ce_px+pe_px,1))
    warn_at=max(20.0,0.08*max(ce_px+pe_px,1))
    blocked=abs(residual)>hard
    warning=""
    if blocked:
        warning=f"STRIKE DATA MISMATCH BLOCKED: parity residual {residual:+.1f} (CE-PE vs spot-strike) - data is not header strike {int(strike)}; no trades"
    elif abs(residual)>warn_at:
        warning=f"PRICE CHECK: parity residual {residual:+.1f} (CE-PE vs spot-strike) - verify strike/expiry/time vs OptionStar"
    return {"ok": not blocked, "blocked": blocked, "parity_residual": residual,
            "threshold": round(hard,2), "warning": warning}
def _data_ctx(index=None, strike=None, exp=None, pending=False):
    return {"index": index if index is not None else state.get("index",""),
            "strike": int(strike if strike is not None else state.get("selected_strike",0) or 0),
            "exp": exp if exp is not None else state.get("selected_exp",""),
            "date": datetime.now(IST).strftime("%Y-%m-%d"), "pending": bool(pending)}
def _ctx_matches(ctx):
    if not isinstance(ctx,dict) or ctx.get("pending"): return False
    return (ctx.get("index")==state.get("index")
            and int(ctx.get("strike",0) or 0)==int(state.get("selected_strike",0) or 0)
            and (not ctx.get("exp") or not state.get("selected_exp") or ctx.get("exp")==state.get("selected_exp")))
def _clear_stale_data(reason, ctx=None):
    """Clear chart/sig/pnl/phase1 on strike/index/exp change so old
    strike panels/trades never sit under the new header while the
    new chain/bars load (31 Dec 81500 panels under 81800 header)."""
    ctx=ctx or _data_ctx(pending=True); ctx=dict(ctx); ctx["pending"]=True
    state["data_context"]=ctx; state["data_warning"]=reason
    state["chart"]=list(); state["ce_ltp"]=0.0; state["pe_ltp"]=0.0
    state["ce_open"]=0.0; state["pe_open"]=0.0
    state["sig"]={"status":f"⏸ WAIT [{reason}]","bg":"#334155","dir":0,"trades":0,
        "history_trades":0,"replay_trades":0,"entry":0.0,"sl":0.0,"sl_pts":0.0,"peak":0.0,
        "side":"","time":"--:--","trail_sl":0.0,"swing_low":0.0,"swing_sl":0.0,
        "step_trail_sl":0.0,"sl_source":"","exit_reason":"","last_exit_reason":"",
        "target_px":0.0,"target_pct":0.0,"locked_pts":0.0,"locked_rs":0.0,
        "peak_profit_pts":0.0,"ce_mid":0.0,"pe_mid":0.0,"ce_vwap":0.0,"pe_vwap":0.0,
        "ce_ts":0.0,"pe_ts":0.0,"pills":list(),"markers":list(),"data_context":ctx,
        "poc_guard":_poc_guard(),"simple_config":_simple_cfg(),"manual_poc":_manual_poc()}
    _cfg=_simple_cfg()
    state["pnl"]={"net_pts":0.0,"net_rs":0.0,"wins":0,"losses":0,"open_pts":0.0,"open_rs":0.0,
        "history":list(),"live_history":list(),"live_net_rs":0.0,"live_net_pts":0.0,
        "live_trades":0,"replay_trades":0,"history_trades":0,"history_from":"09:15",
        "live_from":state.get("start_hm","09:15"),"max_trades_history":_cfg["max_trades_history"],
        "max_trades_live":_cfg["max_trades_live"],"entry_until":_cfg["entry_until"],
        "data_context":ctx,"poc_guard":_poc_guard()}
    state["phase1"]={"direction":"WAIT",
        "simple_rule":{"label":"WAIT","strong_dir":0,"range_bound":False,"ce":{},"pe":{},
                       "poc_guard":_poc_guard(),"blocked_reason":reason},
        "data_quality":{"parity_residual":0.0,"warning":reason,"blocked":True,"poc_guard":_poc_guard()},
        "data_context":ctx,"multitrend":{"label":"NEUTRAL","score":0.0,"ce_green":0,"ce_red":5,
            "pe_green":0,"pe_red":5,"ce_dots":"RRRRR","pe_dots":"RRRRR","ce_checks":list(),"pe_checks":list(),"strike_rows":list()},
        "market_trend":{"label":"NEUTRAL","confidence_pct":50.0,"net_vote":0.0,"votes":list()},
        "straddle":{"value":0.0,"vwap":0.0,"tloc":0.0,"tloc_upper":0.0,"tloc_lower":0.0,"trend":"FLAT","raise_flag":"NONE"},
        "str_zero":{"value":0.0,"label":"WAIT","series":list()},"poc_history":list(),
        "ce_last":0.0,"pe_last":0.0,"ce_poc":0.0,"pe_poc":0.0,"ce_vwap":0.0,"pe_vwap":0.0,
        "legs":{"ce_last":0.0,"pe_last":0.0,"ce_poc":0.0,"pe_poc":0.0,"ce_vwap":0.0,"pe_vwap":0.0},
        "poc_method":{"ce":"candle","pe":"candle"},
        "manual_poc":_manual_poc(),"poc_auto":{"ce":0.0,"pe":0.0},"strike_table":list(),
        "power":{"call_power":0,"put_power":0,"sentiment":"Neutral","history":list()},
        "cvd":{"ce":0,"pe":0,"ce_change_5":0,"pe_change_5":0,"signal_label":"WAIT"},
        "cvd_alert":{"active":False},"retest_alert":{"active":False},
        "dex":{"ce":list(),"pe":list(),"ce_poc":0.0,"pe_poc":0.0,"ce_total_vol":0,"pe_total_vol":0,"net":0},
        "dom":{"label":"DOM (approx)","ce_buy_vol":0,"ce_sell_vol":0,"pe_buy_vol":0,"pe_sell_vol":0,"bars":0},
        "smi":{"enabled":False,"strong_dir":0,"label":"WAIT","series":list()},
        "cpr":{"pivot":0.0,"mode":"WAIT"},"msv":{"label":"NEUTRAL","rows":list(),"ce_score":0.0,"pe_score":0.0}}
def _simple_series(bars, manual_poc=None):
    # Keep 1:1 alignment with input bars (31 Dec 14:45): filtering
    # zero-price bars shifted every later TS/marker index vs chart.
    bars=list(bars or [])
    if not bars: return []
    _mpoc=_manual_poc(manual_poc)  # manual POC (OptionStar) overrides auto
    _pguard=_poc_guard(_mpoc)  # POC optional alert-only, never gates entry
    str_series=compute_str_zero(bars)["series"]
    # compute_str_zero series may be shorter if bars filtered differently; align tail
    str_vals=[x["value"] for x in str_series]
    if len(str_vals)<len(bars): str_vals=[0.0]*(len(bars)-len(str_vals))+str_vals
    out=[]; sum_ce_pv=sum_ce_v=sum_pe_pv=sum_pe_v=0.0; ce_sm=pe_sm=0.0
    ce_bins={}; pe_bins={}; ce_poc=pe_poc=0.0; gamma_ema=None
    ce_streak=pe_streak=0; ce_cross_age=999; pe_cross_age=999; crosses=[]; ce_str_ema=pe_str_ema=0.0
    _first_valid=True; ce_open_cross=pe_open_cross=False  # dominant-from-open episode (31 Dec 14:58)
    ce_ts_prev=pe_ts_prev=None
    ce_ts_dot=pe_ts_dot=False
    ce_ts_age=pe_ts_age=999  # bars since TS zero-cross up (dot); 999 = no dot / TS<=0 / seeded
    ce_touch_age=pe_touch_age=999  # bars since low tested POC zone (bounce)
    for i,b in enumerate(bars):
        cc,pc=float(b.get("cc",0) or 0),float(b.get("pc",0) or 0)
        if cc<=0 or pc<=0:  # placeholder, index alignment preserved
            ce_cross_age=pe_cross_age=ce_ts_age=pe_ts_age=999
            out.append({"t":str(b.get("t","")),"ce_ts":round(ce_ts_prev or 0.0,2),"pe_ts":round(pe_ts_prev or 0.0,2),
                "ce_str":round(ce_str_ema,2),"pe_str":round(pe_str_ema,2),"str_zero":0.0,
                "gamma_ce":round(gamma_ema or 0.0,3),"gamma_pe":round(-(gamma_ema or 0.0),3),
                "ce_ts_streak":0,"pe_ts_streak":0,"ce_ts_dot":False,"pe_ts_dot":False,
                "ce_cross_age":999,"pe_cross_age":999,"ce_ts_cross_age":999,"pe_ts_cross_age":999,
                "ce_poc":round(_mpoc["ce"] or ce_poc,2),"pe_poc":round(_mpoc["pe"] or pe_poc,2),
                "ce_poc_auto":round(ce_poc,2),"pe_poc_auto":round(pe_poc,2),
                "ce_poc_manual":bool(_mpoc["ce"]),"pe_poc_manual":bool(_mpoc["pe"]),
                "ce_above_vwap_poc":False,"pe_above_vwap_poc":False,"ce_extended":False,"pe_extended":False,
                "ce_vwap":0.0,"pe_vwap":0.0,"range_bound":True,"recent_crosses":0,
                "ce_bounce":False,"pe_bounce":False,"ce_poc_touch":False,"pe_poc_touch":False,
                "ce_poc_cross":False,"pe_poc_cross":False,"ce_discounted":False,"pe_discounted":False,
                "ce_touch_age":999,"pe_touch_age":999,"ce_strong":False,"pe_strong":False,
                "ce_aligned":False,"pe_aligned":False,"aligned_dir":0,"aligned_kind":"",
                "ce_str_ok":False,"pe_str_ok":False,"poc_guard_ok":_pguard["ok"],"poc_missing":_pguard["missing"],
                "strong_dir":0})
            continue
        co,po=float(b.get("co",cc) or cc),float(b.get("po",pc) or pc)
        ch,cl=float(b.get("ch",cc) or cc),float(b.get("cl",cc) or cc)
        ph,pl=float(b.get("ph",pc) or pc),float(b.get("pl",pc) or pc)
        cv=max(float(b.get("cv",1) or 1),1.0); pv=max(float(b.get("pv",1) or 1),1.0)
        sum_ce_pv+=((ch+cl+cc)/3.0)*cv; sum_ce_v+=cv; ce_vw=sum_ce_pv/sum_ce_v
        sum_pe_pv+=((ph+pl+pc)/3.0)*pv; sum_pe_v+=pv; pe_vw=sum_pe_pv/sum_pe_v
        # developing POC first: TS uses POC distance (morning bounce)
        for leg,bins in (("ce",ce_bins),("pe",pe_bins)):
            contrib,_v=_bar_profile_bins(b,leg)
            for px,v in contrib.items(): bins[px]=bins.get(px,0.0)+v
        if ce_bins:
            ch_bin,ch_sc,ce_sc=_poc_challenger(ce_bins)
            if ce_poc==0 or ch_bin==ce_poc or ch_sc>ce_sc.get(ce_poc,0)*1.25: ce_poc=ch_bin
        if pe_bins:
            ch_bin,ch_sc,pe_sc=_poc_challenger(pe_bins)
            if pe_poc==0 or ch_bin==pe_poc or ch_sc>pe_sc.get(pe_poc,0)*1.25: pe_poc=ch_bin
        _ce_poc_eff=_mpoc["ce"] or ce_poc; _pe_poc_eff=_mpoc["pe"] or pe_poc
        # POC-bounce touch: low came into POC zone (<=POC+4%)
        ce_touch_age=0 if (_ce_poc_eff and cl<=_ce_poc_eff*1.04) else ce_touch_age+1
        pe_touch_age=0 if (_pe_poc_eff and pl<=_pe_poc_eff*1.04) else pe_touch_age+1
        # TS v3 FAST SQUARE (31 Dec 13:53, Ramesh: still wrong).
        # Screenshot compare 13:43/13:51 Sensex 81800: OptionStar TS
        # saturates PE ~+95 / CE ~-100 all morning, flips vertical in
        # 1-3 bars on CE spike ~12:55, dots at every zero cross,
        # both legs can be negative in reversal (CE ~-60, PE ~-100).
        # TS v2 slow sine (+-60, 30-min transitions) was wrong shape.
        # Fix: dominance ln(CE/PE) + own VWAP-distance + 3-bar momentum,
        # tanh saturation, single fast EMA alpha 0.85, rate cap
        # 80 pts/min (near-vertical, not instant), seed at target.
        # Calibrated: morning CE40/PE330 -> CE -100/PE +100;
        # spike CE320/PE42 -> CE +100/PE -100; 13:43 CE92/PE85
        # falling -> CE ~-55 (OptionStar ~-60). Dots = every zero
        # cross up, like OptionStar (entry flicker controlled by
        # aligned fresh cross+dot in evaluate, no cooldown/lock,
        # not by distorting TS chart).
        def _cap(v,lim=10.0): return max(-lim,min(lim,v))
        _dom=math.log(cc/pc) if cc>0 and pc>0 else 0.0
        _r3=bars[max(0,i-3)]
        _ce_dist0=((cc-ce_vw)/ce_vw*100.0) if ce_vw else 0.0
        _pe_dist0=((pc-pe_vw)/pe_vw*100.0) if pe_vw else 0.0
        _ce_mom3=_cap((cc/float(_r3["cc"])-1)*100.0,15.0) if float(_r3["cc"]) else 0.0
        _pe_mom3=_cap((pc/float(_r3["pc"])-1)*100.0,15.0) if float(_r3["pc"]) else 0.0
        ce_target=100.0*math.tanh(1.8*_dom+0.5*math.tanh(_ce_dist0/10.0)+0.4*math.tanh(_ce_mom3/5.0))
        pe_target=100.0*math.tanh(-1.8*_dom+0.5*math.tanh(_pe_dist0/10.0)+0.4*math.tanh(_pe_mom3/5.0))
        if ce_ts_prev is None:  # seed at target, no fake early cross
            ce_ts,pe_ts=ce_target,pe_target
        else:
            ce_ts=ce_ts_prev+max(-80.0,min(80.0,0.85*(ce_target-ce_ts_prev)))
            pe_ts=pe_ts_prev+max(-80.0,min(80.0,0.85*(pe_target-pe_ts_prev)))
        ce_ts=max(-100.0,min(100.0,ce_ts)); pe_ts=max(-100.0,min(100.0,pe_ts))
        ce_ts_dot=bool(ce_ts_prev is not None and ce_ts_prev<=0.0<ce_ts)
        pe_ts_dot=bool(pe_ts_prev is not None and pe_ts_prev<=0.0<pe_ts)
        _ce_ts_prev_val,_pe_ts_prev_val=ce_ts_prev,pe_ts_prev
        # Age of TS dot: seeded-positive at open has NO dot (age 999),
        # so held-from-open dominance can never look like a fresh signal.
        ce_ts_age=0 if ce_ts_dot else (min(999,ce_ts_age+1) if ce_ts>0 else 999)
        pe_ts_age=0 if pe_ts_dot else (min(999,pe_ts_age+1) if pe_ts>0 else 999)
        ce_ts_prev,pe_ts_prev=ce_ts,pe_ts
        ce_streak=ce_streak+1 if ce_ts>0 else 0
        pe_streak=pe_streak+1 if pe_ts>0 else 0
        ce_dist=((cc-ce_vw)/ce_vw*100.0) if ce_vw else 0.0
        pe_dist=((pc-pe_vw)/pe_vw*100.0) if pe_vw else 0.0
        _r5=bars[max(0,i-5)]
        ce_mom=max(-15.0,min(15.0,(cc/float(_r5["cc"])-1)*100.0)) if float(_r5["cc"]) else 0.0
        pe_mom=max(-15.0,min(15.0,(pc/float(_r5["pc"])-1)*100.0)) if float(_r5["pc"]) else 0.0
        gamma_raw=max(-15.0,min(15.0,(ce_ts-pe_ts)/7.0))
        _ga=0.60 if i<60 else 0.35
        gamma_ema=_ga*gamma_raw+(1-_ga)*(gamma_ema or 0.0)
        # STR SLOW per-leg (31 Dec 14:32, Ramesh: still wrong).
        # Screenshot 14:26 Sensex 81800: OptionStar STR is NOT a
        # mirror/square wave - PE flat ~+30 all morning while CE
        # drifts -20 -> -100, CE spike crosses 0 slowly to ~+40,
        # PE falls to ~-90. Ours was mirror legs +-40/-95 square
        # (fast EMA alpha .25/.18 + tanh(v/7) saturation).
        # Fix: each leg independent (not mirror), target mainly
        # asymmetric dominance ln(leg/other): dominant leg caps
        # ~+35 (PE flat +30 morning), subordinate falls to ~-90
        # (CE drift), + 20% log(price/VWAP) tilt so legs differ.
        # Slow EMA alpha 0.05 (~20-bar lag) + rate cap 3 pts/min,
        # seed 0. Spike cross therefore takes ~20 min, like
        # OptionStar, not 1-3 bars. STR optional, never a gate.
        def _str_target(px,other,vw):
            if px<=0 or other<=0: return 0.0
            _dom=math.log(px/other)
            _dt=35.0*math.tanh(_dom/0.8) if _dom>=0 else -95.0*math.tanh(-_dom/1.2)
            _lr=math.log(px/vw) if vw>0 else 0.0
            _vt=40.0*math.tanh(_lr/0.15) if _lr>=0 else -100.0*math.tanh(-_lr/0.75)
            return 0.8*_dt+0.2*_vt
        def _str_step(prev,target):
            return prev+max(-3.0,min(3.0,0.05*(target-prev)))
        ce_str_ema=_str_step(ce_str_ema,_str_target(cc,pc,ce_vw))
        pe_str_ema=_str_step(pe_str_ema,_str_target(pc,cc,pe_vw))
        ce_str_v=round(ce_str_ema,2); pe_str_v=round(pe_str_ema,2)
        str_v=round((ce_str_v-pe_str_v)/4.0,3)  # compat scale
        recent_crosses=sum(1 for x in crosses if i-x<30)
        range_bound=bool(abs(ce_str_v-pe_str_v)<15.0 or recent_crosses>=3)
        # TS>0 priority gate; streak>=3 (continue dot) optional, shown only.
        # Aggressive acceptance (31 Dec 10:27): price > VWAP and > POC,
        # not extended >12% above VWAP (chasing expiry spikes at +14-29%
        # above VWAP wasted all 3 trades before 10:27). Candle: green OR
        # close above prev close (red-candle flicker broke strong state).
        prev=bars[i-1] if i else b
        _prev_cc=float(prev.get("cc",0) or 0); _prev_pc=float(prev.get("pc",0) or 0)
        _prev_valid=bool(i and _prev_cc>0 and _prev_pc>0)
        # Price-cross age: 999 unless leg is currently above other and
        # the cross up happened recently (or dominant-from-open seed).
        # Dominant-from-open (31 Dec 14:58, Ramesh: PE entry blocked
        # all morning): PE was already >> CE at 09:15, so no fresh
        # price cross ever occurred and cross_age stayed 999 - the
        # aligned rule could NEVER enter PE, while an opening-noise
        # CE cross could. Symmetric fix: a leg dominant by >=10% on
        # the first valid bar (<=09:20 only, so a midday restart /
        # truncated series cannot fake it) counts as crossed at the
        # open; entry still needs next-bar confirmation (evaluate
        # i>=1, still above, TS>0). Flag clears when dominance lost.
        _bt=str(b.get("t",""))
        if _first_valid and _bt<="09:20":
            if cc>=pc*1.10: ce_cross_age=0; ce_open_cross=True; crosses.append(i)
            if pc>=cc*1.10: pe_cross_age=0; pe_open_cross=True; crosses.append(i)
        _seeded=_first_valid and (ce_open_cross or pe_open_cross); _first_valid=False
        if _prev_valid and _prev_cc<=_prev_pc and cc>pc: ce_cross_age=0; ce_open_cross=False; crosses.append(i)
        elif cc>pc:
            if not _seeded: ce_cross_age=min(999,ce_cross_age+1)
        else: ce_cross_age=999; ce_open_cross=False
        if _prev_valid and _prev_pc<=_prev_cc and pc>cc: pe_cross_age=0; pe_open_cross=False; crosses.append(i)
        elif pc>cc:
            if not _seeded: pe_cross_age=min(999,pe_cross_age+1)
        else: pe_cross_age=999; pe_open_cross=False
        # Two acceptance paths, both TS>0 priority:
        # A) Normal: >=99% VWAP, >POC, cap 8% VWAP / 10% POC (no late
        #    chase, 31 Dec 12:06 PE294 vs VWAP270/POC262 blocked).
        # B) POC bounce (morning/09:54): low tested POC zone within
        #    10 bars, price reclaimed >POC, VWAP gate relaxed to 92%
        #    (open-spike VWAP distortion), cap POC+18% - entry is at
        #    reclaim near POC, not extended chase (no recent touch =
        #    path B closed, so 12:06-style chase stays blocked).
        ce_bounce=bool(ce_touch_age<=10 and cc>_ce_poc_eff)  # info only
        pe_bounce=bool(pe_touch_age<=10 and pc>_pe_poc_eff)  # info only
        # ENTRY = 2 conditions only (31 Dec 13:23): price cross above
        # other leg + TS leg > 0. STR optional (crosses late, no gate),
        # Gamma removed, no POC/VWAP/extended validation: below POC =
        # discounted, entry allowed; spike far above stale POC allowed.
        ce_strong=bool(ce_ts>0 and cc>pc)
        pe_strong=bool(pe_ts>0 and pc>cc)
        # both cannot be strong (price cross opposite); keep stronger TS if data glitch
        if ce_strong and pe_strong:
            if ce_ts>=pe_ts: pe_strong=False
            else: ce_strong=False
        # ALIGNED entry (31 Dec 14:45, Ramesh circled false STRONGs):
        # raw strong was true for hours (leg held above + TS>0), and
        # at-start/retest entries fired with no fresh price cross and
        # no TS dot near the marker. Aligned = marker sits on the
        # price cross: cross up <=3 bars ago, and either the cross
        # itself is <=2 bars old (TS already >0, gradual trend where
        # TS dot legitimately leads) or the TS dot is <=2 bars old
        # (dot completes the signal just after the cross). Plus cross
        # margin >=1% (not a 5-paise touch) and TS rising/saturated.
        # Held-above with a fresh TS dip/recross (retest) or seeded
        # TS at open can never align. No cooldown, no episode lock:
        # a new fresh cross can enter immediately after an exit.
        # Symmetric aligned paths (31 Dec 14:58) - whichever of the
        # 2 buy conditions completes LAST, marker on that event:
        # A) fresh price cross (<=3 bars) + TS>0 rising, margin>=1%.
        #    Opening-noise guard: a cross before 09:20 must HOLD to
        #    the next bar (cross_age>=1) - false CE 09:18 crossed on
        #    an opening print and reversed immediately; dominant PE
        #    had no cross at all. Opening-dominance seed is exempt
        #    (it is confirmed on the next bar by evaluate i>=1) and
        #    its window extends to 15 bars if a TS dot completes it.
        # B) held-above TS dot: leg already above other last bar too,
        #    TS crosses up TODAY (dot bar, age 0), margin>=10% (clear
        #    dominance, not chop) - PE morning continuation / CE
        #    afternoon continuation, entry exactly on the TS dot.
        # No cooldown, no lock; one trade per aligned event.
        _open_noise=bool(_bt<"09:20")
        def _aligned(strong,cross_age,ts_age,px,other,ts,ts_prev,open_cross,prev_above):
            if not strong: return ""
            # opening dominance: TS seeded strong (>=50) counts even if
            # easing off the open spike (PE TS 96->93 in test was blocked)
            _rising=bool(ts_prev is not None and (ts>ts_prev or ts>=95.0 or (open_cross and ts>=50.0)))
            if (cross_age<=3 and (cross_age<=2 or ts_age<=2)
                    and px>=other*1.01 and _rising
                    and not (_open_noise and cross_age==0 and not open_cross)):
                return "open" if open_cross else "cross"
            if open_cross and cross_age<=15 and ts_age<=2 and px>=other*1.01 and _rising:
                return "open"
            if ts_age==0 and prev_above and px>=other*1.10:
                return "tsdot"
            return ""
        ce_kind=_aligned(ce_strong,ce_cross_age,ce_ts_age,cc,pc,ce_ts,_ce_ts_prev_val,
                         ce_open_cross,bool(_prev_valid and _prev_cc>_prev_pc))
        pe_kind=_aligned(pe_strong,pe_cross_age,pe_ts_age,pc,cc,pe_ts,_pe_ts_prev_val,
                         pe_open_cross,bool(_prev_valid and _prev_pc>_prev_cc))
        ce_aligned,pe_aligned=bool(ce_kind),bool(pe_kind)
        if ce_aligned and pe_aligned:
            if ce_ts>=pe_ts: pe_aligned=False; pe_kind=""
            else: ce_aligned=False; ce_kind=""
        aligned_kind=ce_kind if ce_aligned else (pe_kind if pe_aligned else "")
        out.append({"t":str(b.get("t","")),"ce_ts":round(ce_ts,2),"pe_ts":round(pe_ts,2),
            "ce_str":ce_str_v,"pe_str":pe_str_v,"str_zero":round(str_v,3),
            "gamma_ce":round(gamma_ema,3),"gamma_pe":round(-gamma_ema,3),
            "ce_ts_streak":ce_streak,"pe_ts_streak":pe_streak,"ce_ts_dot":ce_ts_dot,"pe_ts_dot":pe_ts_dot,
            "ce_cross_age":ce_cross_age,"pe_cross_age":pe_cross_age,
            "ce_ts_cross_age":ce_ts_age,"pe_ts_cross_age":pe_ts_age,
            "ce_aligned":ce_aligned,"pe_aligned":pe_aligned,
            "aligned_dir":1 if ce_aligned else (-1 if pe_aligned else 0),"aligned_kind":aligned_kind,
            "ce_poc":round(_ce_poc_eff,2),"pe_poc":round(_pe_poc_eff,2),
            "ce_poc_auto":round(ce_poc,2),"pe_poc_auto":round(pe_poc,2),
            "ce_poc_manual":bool(_mpoc["ce"]),"pe_poc_manual":bool(_mpoc["pe"]),
            "ce_above_vwap_poc":bool(cc>ce_vw and cc>_ce_poc_eff),"pe_above_vwap_poc":bool(pc>pe_vw and pc>_pe_poc_eff),
            "ce_extended":bool(ce_vw and (cc>ce_vw*1.08 or cc>_ce_poc_eff*1.10)),"pe_extended":bool(pe_vw and (pc>pe_vw*1.08 or pc>_pe_poc_eff*1.10)),
            "ce_vwap":round(ce_vw,2),"pe_vwap":round(pe_vw,2),
            "range_bound":range_bound,"recent_crosses":recent_crosses,
            "ce_bounce":ce_bounce,"pe_bounce":pe_bounce,
            "ce_poc_touch":bool(_ce_poc_eff and cl<=_ce_poc_eff<=ch),
            "pe_poc_touch":bool(_pe_poc_eff and pl<=_pe_poc_eff<=ph),
            "ce_poc_cross":bool(_ce_poc_eff and i and (_prev_cc-_ce_poc_eff)*(cc-_ce_poc_eff)<0),
            "pe_poc_cross":bool(_pe_poc_eff and i and (_prev_pc-_pe_poc_eff)*(pc-_pe_poc_eff)<0),
            "ce_discounted":bool(_ce_poc_eff and cc<_ce_poc_eff),
            "pe_discounted":bool(_pe_poc_eff and pc<_pe_poc_eff),
            "ce_touch_age":ce_touch_age,"pe_touch_age":pe_touch_age,
            "ce_strong":ce_strong,"pe_strong":pe_strong,
            "ce_str_ok":bool(ce_str_v>0),"pe_str_ok":bool(pe_str_v>0),  # STR info only, not a gate
            "poc_guard_ok":_pguard["ok"],"poc_missing":_pguard["missing"],
            "strong_dir":1 if ce_strong else (-1 if pe_strong else 0)})
    return out

def compute_simple_rule(bars, trades_today=0, cfg=None, manual_poc=None):
    cfg=_simple_cfg(cfg); _mpoc=_manual_poc(manual_poc)
    series=_simple_series(bars, manual_poc=_mpoc)
    if not series:
        _pg=_poc_guard(_mpoc)
        return {"label":"WAIT","strong_dir":0,"range_bound":False,"target_pct_next":cfg["target_pct"],"config":cfg,"manual_poc":_mpoc,"poc_guard":_pg,"blocked_reason":_pg["reason"],"ts_priority":True,"dot_optional":True,"str_optional":True,"gamma_gate":False,"ce":{},"pe":{},"series":[]}
    last=series[-1]; b=bars[-1]
    target_pct=_next_target_pct(cfg, last["range_bound"], trades_today)
    # STRONG label only on ALIGNED fresh cross+dot (31 Dec 14:45);
    # raw held-above+TS>0 is condition state, not a buy signal.
    _adir=last.get("aligned_dir",0)
    label="STRONG CE BUY" if _adir==1 else ("STRONG PE BUY" if _adir==-1 else "WAIT")
    _pg=_poc_guard(_mpoc)
    return {"label":label,"strong_dir":_adir,"aligned_dir":_adir,"raw_strong_dir":last["strong_dir"],"range_bound":last["range_bound"],
        "target_pct_next":target_pct,"recent_crosses":last["recent_crosses"],"config":cfg,"manual_poc":_mpoc,
        "poc_guard":_pg,"blocked_reason":_pg["reason"],
        "ts_priority":True,"dot_optional":True,"str_optional":True,"gamma_gate":False,
        "ce":{"price":round(float(b.get("cc",0) or 0),2),"str":last["ce_str"],"ts":last["ce_ts"],"ts_streak":last["ce_ts_streak"],"dot_continue":last["ce_ts_streak"]>=3,"gamma":last["gamma_ce"],"poc":last["ce_poc"],"poc_auto":last.get("ce_poc_auto",0),"poc_manual":last.get("ce_poc_manual",False),"vwap":last["ce_vwap"],"price_cross":bool(float(b.get("cc",0) or 0)>float(b.get("pc",0) or 0)),"above_vwap_poc":last.get("ce_above_vwap_poc",False),"extended":last.get("ce_extended",False),"strong":last["ce_strong"],"aligned":last.get("ce_aligned",False),"cross_age":last.get("ce_cross_age",999),"ts_cross_age":last.get("ce_ts_cross_age",999)},
        "pe":{"price":round(float(b.get("pc",0) or 0),2),"str":last["pe_str"],"ts":last["pe_ts"],"ts_streak":last["pe_ts_streak"],"dot_continue":last["pe_ts_streak"]>=3,"gamma":last["gamma_pe"],"poc":last["pe_poc"],"poc_auto":last.get("pe_poc_auto",0),"poc_manual":last.get("pe_poc_manual",False),"vwap":last["pe_vwap"],"price_cross":bool(float(b.get("pc",0) or 0)>float(b.get("cc",0) or 0)),"above_vwap_poc":last.get("pe_above_vwap_poc",False),"extended":last.get("pe_extended",False),"strong":last["pe_strong"],"aligned":last.get("pe_aligned",False),"cross_age":last.get("pe_cross_age",999),"ts_cross_age":last.get("pe_ts_cross_age",999)},
        "series":series[-60:],
        "trail_mode":cfg["trail_mode"],"trail_step_pct":cfg["trail_step_pct"],"rule":f"Aligned fresh price cross / opening dominance / held-above TS dot + TS>0 = STRONG BUY (STR optional, Gamma removed, POC alert only); {'Trend trail: target '+format(cfg['target_pct'],'g')+'%'+(' (0 = trail ON from entry)' if cfg['target_pct']==0 else '')+' activates '+format(cfg['trail_step_pct'],'g')+'% step SL on every trade, exit TS cross down / price cross back / trail SL' if cfg['trail_mode']=='trend' else 'Fixed target '+format(cfg['target_pct'],'g')+'% (range/2nd '+format(cfg['target_pct_small'],'g')+'%; 0 = no target exit)'}, SL {cfg['sl_pct']:g}%"}

def _trend_trail_sl(entry_px, peak_px, step_pct=5.0):
    """Stepped trend-trail SL: locks one step behind peak profit.
    peak +10% step5 -> SL entry+5%; +15% -> +10%; +5% -> entry.
    Returns 0 before first full step."""
    try:
        entry_px=float(entry_px); peak_px=float(peak_px); step_pct=max(1.0,min(20.0,float(step_pct)))
    except Exception: return 0.0
    if entry_px<=0 or peak_px<=entry_px: return 0.0
    import math as _m
    steps=int(_m.floor(((peak_px/entry_px)-1.0)*100.0/step_pct + 1e-9))
    if steps<1: return 0.0
    return round(entry_px*(1.0+max(0,steps-1)*step_pct/100.0),2)
def _simple_sl(entry_px, lows=None, sl_pct=8.0):
    """SL % only (31 Dec 13:23): entry x (1 - sl_pct/100). Swing-low
    SL removed with Gamma exit; `lows` kept for call compatibility."""
    if entry_px<=0: return 0.0,"initial"
    try: sl_pct=max(0.5,min(30.0,float(sl_pct)))
    except Exception: sl_pct=8.0
    return round(entry_px*(1-sl_pct/100.0),2),f"percent_{sl_pct:g}"

def compute_phase1(bars, strike_map=None, selected_strike=0, step=50, spot=0.0,
                   zone_res=0.0, zone_sup=0.0, context_key="", tick_profile=None,
                   smi_enabled=True, cpr=None, simple_cfg=None, manual_poc=None):
    """Bundle indicators: MSV Market Trend, STR-zero MultiTrend, Power
    delta, POC history, DEX/DOM. Trend labels are 3-minute confirmed;
    raw labels + pending counts are exposed for transparency."""
    bars = [b for b in (bars or []) if (float(b.get("cc",0) or 0)>0 or float(b.get("pc",0) or 0)>0) and str(b.get("t","09:15"))<="15:30"]
    minute=str(bars[-1].get("t","")) if bars else ""
    key=context_key or str(selected_strike)
    straddle = compute_straddle(bars)
    # POC first so dots/MSV/display all use SAME POC (31 Dec dot mismatch)
    ce_vwap, ce_poc = _leg_vwap_poc(bars, "ce")
    pe_vwap, pe_poc = _leg_vwap_poc(bars, "pe")
    _candle_tot = {"ce": sum(float(b.get("cv",0) or 0) for b in bars),
                   "pe": sum(float(b.get("pv",0) or 0) for b in bars)}
    _tick_ready_map = {}
    poc_method = {"ce": "candle", "pe": "candle"}
    if tick_profile:
        for _leg in ("ce","pe"):
            _tick_ready_map[_leg] = _tick_ready(tick_profile.get(_leg), _candle_tot[_leg])
        if _tick_ready_map.get("ce"): ce_poc = tick_profile["ce"]["poc"]; poc_method["ce"]="tick"
        if _tick_ready_map.get("pe"): pe_poc = tick_profile["pe"]["poc"]; poc_method["pe"]="tick"
    _mpoc=_manual_poc(manual_poc); _poc_auto={"ce":round(ce_poc,2),"pe":round(pe_poc,2)}
    if _mpoc["ce"]: ce_poc=_mpoc["ce"]; poc_method["ce"]="manual"
    if _mpoc["pe"]: pe_poc=_mpoc["pe"]; poc_method["pe"]="manual"
    _poc_map={"ce":ce_poc,"pe":pe_poc}
    dots = compute_multitrend(bars, strike_map, selected_strike, step, spot, poc_map=_poc_map)
    str_zero = compute_str_zero(bars)
    msv = compute_msv(bars, strike_map, selected_strike, step, spot, dots, poc_map=_poc_map)
    multi_label,multi_pending,multi_count=_confirmed("multi",str_zero["raw_label"],minute,key,force=abs(str_zero["value"])>=20)
    market_label,market_pending,market_count=_confirmed("market",msv["raw_label"],minute,key,force=abs(msv["ce_score"]-msv["pe_score"])>=1.0)
    multitrend=dict(dots); multitrend.update({"label":multi_label,"raw_label":str_zero["raw_label"],
        "pending_label":multi_pending,"pending_count":multi_count,"str_zero":str_zero["value"]})
    str_zero["label"]=multi_label
    market={"label":market_label,"raw_label":msv["raw_label"],"pending_label":market_pending,
            "pending_count":market_count,"confidence_pct":msv["confidence_pct"],
            "net_vote":round(msv["ce_score"]-msv["pe_score"],3),
            "votes":[{"name":"MSV CE score","vote":msv["ce_score"],"detail":msv["note"]},
                     {"name":"MSV PE score","vote":-msv["pe_score"],"detail":"Sellers SL colour/value aggregate"}]}
    _ce_open=float(bars[0].get("co",0) or 0) if bars else 0.0
    _pe_open=float(bars[0].get("po",0) or 0) if bars else 0.0
    _ce_last=float(bars[-1].get("cc",0) or 0) if bars else 0.0
    _pe_last=float(bars[-1].get("pc",0) or 0) if bars else 0.0
    legs = {"ce_last": round(_ce_last,2), "pe_last": round(_pe_last,2),
            "ce_open": round(_ce_open,2), "pe_open": round(_pe_open,2),
            "ce_ltp_colour": "green" if _ce_open>_ce_last else "red",
            "pe_ltp_colour": "green" if _pe_open>_pe_last else "red",
            "ce_arrow_vs_open": "▼" if _ce_open>_ce_last else "▲",
            "pe_arrow_vs_open": "▼" if _pe_open>_pe_last else "▲",
            "ce_poc": round(ce_poc, 2), "pe_poc": round(pe_poc, 2),
            "ce_poc_auto": _poc_auto["ce"], "pe_poc_auto": _poc_auto["pe"],
            "ce_poc_manual": bool(_mpoc["ce"]), "pe_poc_manual": bool(_mpoc["pe"]),
            "ce_poc_method": poc_method["ce"], "pe_poc_method": poc_method["pe"],
            "ce_vwap": round(ce_vwap, 2), "pe_vwap": round(pe_vwap, 2)}
    power = compute_power(bars)
    if bars:
        prev=_power_history[-1] if _power_history and _power_history[-1]["time"]!=minute else (_power_history[-2] if len(_power_history)>1 else None)
        def pct(new,old):
            return round((new-old)/abs(old)*100.0,2) if old else 0.0
        snap={"time":minute,"call_power":power["call_power"],"put_power":power["put_power"],
              "sentiment":power["sentiment"],
              "call_change_pct":pct(power["call_power"],prev["call_power"]) if prev else 0.0,
              "put_change_pct":pct(power["put_power"],prev["put_power"]) if prev else 0.0}
        if _power_history and _power_history[-1]["time"]==minute: _power_history[-1]=snap
        else:
            _power_history.append(snap); del _power_history[:-10]
        row={"time":minute,"call_poc":legs["ce_poc"],"put_poc":legs["pe_poc"],"tloc":straddle["tloc"]}
        if not _poc_history or any(_poc_history[-1][k]!=row[k] for k in ("call_poc","put_poc","tloc")):
            if _poc_history and _poc_history[-1]["time"]==minute: _poc_history[-1]=row
            else: _poc_history.append(row)
            del _poc_history[:-10]
    power["history"]=list(reversed(_power_history))
    # OptionStar mixed = WAIT/VOLATILE: direction only when both agree
    if multi_label=="BULLISH" and market_label=="BULLISH": direction="CALL"
    elif multi_label=="BEARISH" and market_label=="BEARISH": direction="PUT"
    else: direction="WAIT"
    strike_table=msv["rows"] or compute_strike_table(bars, strike_map, selected_strike, step, spot, dots)
    _dex = compute_dex(bars)
    if tick_profile:
        for _leg in ("ce","pe"):
            if _tick_ready_map.get(_leg):
                _bins = tick_profile[_leg].get("bins",{})
                _tot = sum(_bins.values()) or 1.0
                _top = sorted(_bins.items(), key=lambda kv: kv[1], reverse=True)[:8]
                _dex[_leg] = [{"price": round(px,2), "volume": int(round(v)),
                               "pct": round(v/_tot*100.0,1)} for px,v in sorted(_top, reverse=True)]
                _dex[_leg+"_poc"] = legs[_leg+"_poc"]
                _dex[_leg+"_total_vol"] = int(round(tick_profile[_leg].get("raw_total",0)))
    if _mpoc["ce"]: _dex["ce_poc"]=legs["ce_poc"]
    if _mpoc["pe"]: _dex["pe_poc"]=legs["pe_poc"]
    _cvd = compute_cvd(bars, tick=tick_profile, tick_ready=_tick_ready_map)
    _cvd_alert = compute_cvd_alert(bars)
    if tick_profile and _cvd.get("method","").startswith("tick"):
        _alerts = [tick_profile[l].get("alert") for l in ("ce","pe") if tick_profile[l].get("alert")]
        if _alerts:
            _a = _alerts[-1]
            _cvd_alert = {"active": True, "id": _a["id"], "leg": _a["leg"],
                          "direction": _a["direction"], "message": _a["message"],
                          "time": _a["time"], "value": _a["value"],
                          "prev_value": _a["prev_value"],
                          "ce": tick_profile["ce"].get("alert"),
                          "pe": tick_profile["pe"].get("alert")}
    _simple=compute_simple_rule(bars, cfg=simple_cfg, manual_poc=_mpoc)
    _pguard=_poc_guard(_mpoc)
    _parity_g=_parity_guard(_ce_last,_pe_last,spot,selected_strike,step)
    _parity=_parity_g["parity_residual"]; _dq_warn=_parity_g["warning"]  # POC optional: never a warning/block
    if _parity_g["blocked"]:
        direction="WAIT"  # no directional signal on wrong-strike data only
        _simple=dict(_simple); _simple["label"]="WAIT"; _simple["strong_dir"]=0
        _simple["blocked_reason"]=_dq_warn
    return {"direction":direction,"simple_rule":_simple,
            "data_quality":{"parity_residual":_parity,"warning":_dq_warn,
                            "blocked":bool(_parity_g["blocked"]),
                            "parity_blocked":_parity_g["blocked"],"parity_threshold":_parity_g["threshold"],
                            "poc_guard":_pguard},"straddle":straddle,"multitrend":multitrend,
            "market_trend":market,"msv":msv,"str_zero":str_zero,
            "poc_history":list(reversed(_poc_history)),
            "ce_last":legs["ce_last"],"pe_last":legs["pe_last"],
            "ce_poc":legs["ce_poc"],"pe_poc":legs["pe_poc"],
            "ce_vwap":legs["ce_vwap"],"pe_vwap":legs["pe_vwap"],"legs":legs,
            "strike_table":strike_table,"power":power,"cvd":_cvd,
            "cvd_alert":_cvd_alert,
            "retest_alert":compute_retest_alert(legs, minute, prev_legs={"ce_last":float(bars[-2].get("cc",0) or 0) if len(bars)>1 else 0,"pe_last":float(bars[-2].get("pc",0) or 0) if len(bars)>1 else 0}),
            "smi":(dict(compute_smi(bars, legs, power), enabled=True) if smi_enabled else {"enabled":False,"value":0.0,"bias":0.0,"bias_ema":0.0,"bias_pct":0,"call_share":50.0,"put_share":50.0,"volume_multiple":1.0,"diamond":False,"diamond_dir":0,"recent_diamond_dir":0,"diamond_age":None,"diamond_time":"","diamond_multiple":0.0,"strong_dir":0,"label":"WAIT","hold_dir":0,"bar_dir":0,"persistent_dir":0,"streak_dir":0,"streak":0,"series":[]}),
            "cpr":cpr or compute_cpr(spot=spot),
            "poc_method":poc_method,"manual_poc":_mpoc,"poc_auto":_poc_auto,
            "tick_profile":{l:{"poc":tick_profile[l]["poc"],"ticks":tick_profile[l]["ticks"],"raw_total":int(tick_profile[l]["raw_total"]),"ready":bool(_tick_ready_map.get(l))} for l in ("ce","pe")} if tick_profile else {},
            "dex":_dex,"dom":compute_dom(bars)}

def profit_trail_sl(entry_px, peak_px):
    """Stepped profit trail (Ramesh 30 Dec, corrected):
    NOT a tight 10%-below-peak exit. Active after +30% premium
    profit. The reference level sits 18% below peak (peak x 0.82,
    e.g. entry 109.30 / peak 212.50 -> ~174), but the SL only
    ratchets UP in discrete 10% steps from the first lock level
    (first lock = activation peak x 0.82 = entry x 1.30 x 0.82;
    levels = first_lock x 1.10^n). Between steps the SL stays put
    and the trade continues; exit only when premium falls
    to/below the stepped SL. Stepped level never exceeds
    peak x 0.82, so exit distance is always >=18% below peak.
    Replay also takes max() with the previous SL, so the SL
    never decreases. Returns 0.0 when inactive."""
    if entry_px <= 0 or peak_px < entry_px * 1.30:
        return 0.0
    import math
    first_lock = entry_px * 1.30 * 0.82
    # Highest 10% step at or below the 18%-below-peak reference.
    steps = int(math.floor(math.log(peak_px * 0.82 / first_lock) / math.log(1.10) + 1e-9))
    return round(first_lock * (1.10 ** max(0, steps)), 2)

def profit_trail_next(entry_px, peak_px):
    """Next 10% step: (next_trail_sl, peak_needed). The SL steps
    up another 10% only when peak x 0.82 reaches that next level,
    i.e. peak >= next_trail_sl / 0.82."""
    trail = profit_trail_sl(entry_px, peak_px)
    if trail <= 0:
        return 0.0, round(entry_px * 1.30, 2)
    next_trail = round(trail * 1.10, 2)
    return next_trail, round(next_trail / 0.82, 2)

def swing_trail_sl(lows, entry_idx=0, entry_px=0.0, peak_px=0.0, step_trail_px=0.0):
    """Swing-low trail (Ramesh 30 Dec, urgent fix 14:16):
    confirmed swing low = 5-bar fractal low (2 bars each side) on
    1m premium candles, centre after entry. Guards against the
    premature replay exit (~195 on entry 109.30 / peak 366.60):
    swing SL is active ONLY after peak >= entry x 1.30 (same
    activation as the 10% step trail), the swing low must be at
    least 10% above entry, and the swing SL must be ABOVE the
    step-trail floor (otherwise the step floor alone governs, so
    an old fractal low from mid-rise can never undercut it).
    Buffer widened to max(5 pts, 3% of swing low). Only higher
    swing lows ratchet up, never down. Exit on a swing SL
    requires a CLOSE below it, not a wick (see evaluate loop).
    Returns (swing_low, swing_sl), (0.0, 0.0) if inactive/none."""
    if entry_px <= 0 or peak_px < entry_px * 1.30:
        return 0.0, 0.0
    swing_low = 0.0; swing_sl = 0.0
    for c in range(max(2, entry_idx + 1), len(lows) - 2):
        lo = lows[c]
        if lo <= 0 or lo < entry_px * 1.10:
            continue
        if lo < lows[c-2] and lo < lows[c-1] and lo < lows[c+1] and lo < lows[c+2]:
            cand = round(lo - max(5.0, lo * 0.03), 2)
            if cand > step_trail_px and cand > swing_sl:
                swing_sl = cand; swing_low = round(lo, 2)
    return swing_low, swing_sl

def evaluate_priority_signals(bars, is_sensex, lot_qty, spot=0.0, strike=0, step=0, context=None):
    """Ramesh SIMPLE RULE only (31 Dec). Paper replay; live follows sig.

    Entry (confirmed bar, ALIGNED fresh event, 31 Dec 14:45/14:58):
      whichever buy condition completes last - fresh price cross
      (<=3 bars) + TS>0 rising, OR opening dominance (>=10% above
      other leg at 09:15, confirmed next bar; PE morning was
      blocked all day without this), OR held-above TS dot (already
      above last bar, margin>=10%, entry on dot bar). Opening-noise
      cross before 09:20 must hold 1 bar (false CE 09:18). Raw
      held-above + TS>0 with no fresh event is NOT a signal. NO
      cooldown, NO episode lock (Ramesh): a new aligned event
      enters immediately after an exit; one trade per event (one
      opening entry per leg). STR optional, Gamma removed, POC
      alert only. Symmetric CE/PE.
    Exit % only: target cfg% (default 10%; range/2nd default 5%) or
      SL cfg% (default 8%), or EOD force-exit after entry_until.
    History/replay: configurable max (default 0=unlimited) entries until entry_until (default 15:15). Live risk separate: configurable max live (default 3, 0=unlimited), stop 2 consecutive losses, -2500.
    Old ORB/SMI/VWAP-break entries/exits removed from trade logic.

    HISTORY (31 Dec): simulation ALWAYS runs full day from 09:15 so the
    ledger table shows every previous trade after restart / Reset /
    strike switch (replay rows marked replay=True). Entries before
    start_hm are replay-only: they do NOT consume the live 3-trade /
    2-loss / -2500 budget (live counters start at start_hm), so
    showing history never blocks the live signal. Replay phase has
    its own max-3/2-loss budget so morning history is realistic.
    """
    if not bars:
        return state["sig"], state["pnl"]
    _pguard=_poc_guard(state.get("manual_poc"))
    _parity_g=_parity_guard(bars[-1].get("cc"),bars[-1].get("pc"),spot,strike,step or (100 if is_sensex else 50))
    _guard_reason=_parity_g["warning"] if _parity_g["blocked"] else ""
    _guard_blocked=bool(_parity_g["blocked"])  # POC optional alert-only
    series=_simple_series(bars, manual_poc=state.get("manual_poc"))
    # series is 1:1 with bars (zero-price bars are placeholders)
    st_hm=state.get("start_hm","09:15")
    st_mins=(int(st_hm[:2])*60+int(st_hm[3:5])) if len(st_hm)==5 else 0
    active_dir=0; trades_cnt=0; replay_trades=0; hist_trades=0; entry_mins=0; last_exit_reason=""
    _cfg=_simple_cfg()
    entry_px=peak_px=sl_px=init_sl_px=target_px=0.0; target_pct=_cfg["target_pct"]
    trade_trail=False; trail_active=False; step_trail_px=0.0; prev_held_ts=0.0
    entry_idx=-1; entry_t="--:--"; side=""; sl_source=""
    swing_low_px=swing_sl_px=0.0
    pills=[]; markers=[]; closed=[]
    ce_l_h=[]; pe_l_h=[]
    seen_aligned_events=set()  # one trade per aligned cross+dot event; NOT a cooldown/lock
    last_idx=len(bars)-1
    for i,b in enumerate(bars):
        ts=str(b["t"]); mins=int(ts[:2])*60+int(ts[3:5])
        cc,pc=float(b.get("cc",0) or 0),float(b.get("pc",0) or 0); ch,ph=float(b.get("ch",cc) or cc),float(b.get("ph",pc) or pc)
        cl,pl=float(b.get("cl",cc) or cc),float(b.get("pl",pc) or pc)
        ce_l_h.append(cl); pe_l_h.append(pl)
        pt=series[i]
        b["ce_ts"]=pt["ce_ts"]; b["pe_ts"]=pt["pe_ts"]; b["ce_ts_dot"]=pt.get("ce_ts_dot",False); b["pe_ts_dot"]=pt.get("pe_ts_dot",False)
        b["ce_str"]=pt["ce_str"]; b["pe_str"]=pt["pe_str"]
        b["gamma_ce"]=pt["gamma_ce"]; b["gamma_pe"]=pt["gamma_pe"]
        confirmed=i<last_idx
        # Aligned event identity = (dir, price-cross bar, TS-dot bar).
        # Marked seen on first aligned bar even if a trade is active /
        # exit happens that bar, so no late entry on the same event.
        _adir=pt.get("aligned_dir",0)
        _aligned_fresh=False
        if _adir!=0:
            _ca=pt.get("ce_cross_age",999) if _adir==1 else pt.get("pe_cross_age",999)
            _ta=pt.get("ce_ts_cross_age",999) if _adir==1 else pt.get("pe_ts_cross_age",999)
            _kind=pt.get("aligned_kind","cross")
            # one opening entry per leg; tsdot keyed by dot bar;
            # cross keyed by cross+dot bars (999 ages clamped)
            _ekey=(_adir,"open") if _kind=="open" else ((_adir,"tsdot",i-_ta) if _kind=="tsdot" else (_adir,i-min(_ca,60),i-min(_ta,60)))
            if _ekey not in seen_aligned_events:
                seen_aligned_events.add(_ekey); _aligned_fresh=True
        if cc<=0 or pc<=0:
            continue  # zero-price placeholder bar: no exit/entry on fake 0
        _eu_m=int(_cfg["entry_until"][:2])*60+int(_cfg["entry_until"][3:5])
        sess_ok=(9*60+15)<=mins<=_eu_m  # continue entries until 15:15 default
        eod=mins>_eu_m  # force exit after entry_until (15:15 bar can enter, exits next bar)
        # --- exit first (so re-entry same bar impossible) ---
        if active_dir!=0 and confirmed:
            held_px=cc if active_dir==1 else pc
            held_hi=ch if active_dir==1 else ph
            held_lo=cl if active_dir==1 else pl
            peak_px=max(peak_px,held_hi)
            other_px=pc if active_dir==1 else cc
            held_ts=pt.get("ce_ts",0) if active_dir==1 else pt.get("pe_ts",0)
            # Trend capture: target activates stepped trail, not exit.
            if trade_trail and peak_px>=target_px>0:
                trail_active=True
                _cand=_trend_trail_sl(entry_px,peak_px,_cfg["trail_step_pct"])
                if _cand>step_trail_px: step_trail_px=_cand
                if step_trail_px>sl_px:
                    sl_px=step_trail_px; sl_source=f"trend_trail_{_cfg['trail_step_pct']:g}pct"
            target_hit=(not trade_trail) and held_hi>=target_px>0
            # SL on CLOSE/live price, not wick low. Target high-touch.
            sl_hit=held_px<=sl_px
            ts_cross_down=bool(trade_trail and prev_held_ts>0 and held_ts<=0)
            price_cross_back=bool(trade_trail and held_px<=other_px)
            if eod or target_hit or sl_hit or ts_cross_down or price_cross_back:
                if sl_hit:
                    ex_px=sl_px; _is_trail_sl=bool(trail_active and step_trail_px>0 and sl_px>=step_trail_px); reason="trend_trail_sl" if _is_trail_sl else "percent_sl"; tag="📈 TRAIL SL" if _is_trail_sl else "🛑 SL"
                elif ts_cross_down:
                    ex_px=held_px; reason="ts_cross_down"; tag="📉 TS CROSS DOWN"
                elif price_cross_back:
                    ex_px=held_px; reason="price_cross_back"; tag="↩ PRICE CROSS BACK"
                elif target_hit:
                    ex_px=target_px; reason=f"target_{target_pct:g}pct"; tag=f"🎯 TARGET {target_pct:g}%"
                else:
                    ex_px=held_px; reason="eod_1515"; tag="⏰ 3:15 EXIT"
                last_exit_reason=reason; pts=round(ex_px-entry_px,2)
                if True:  # full-day history: replay trades shown too
                    closed.append({"in_t":entry_t,"out_t":ts,"side":side,"replay":bool(entry_mins<st_mins),"sl_px":init_sl_px,
                        "sl_p":round(init_sl_px-entry_px,1),"in_px":entry_px,"out_px":round(ex_px,2),
                        "pts":pts,"rs":round(pts*lot_qty,0),"tag":tag,"peak":round(peak_px,2),
                        "trail_sl":round(sl_px,2),"locked_pts":round(sl_px-entry_px,2),
                        "locked_rs":round((sl_px-entry_px)*lot_qty,0),
                        "swing_low":swing_low_px,"swing_sl":swing_sl_px,"step_trail_sl":round(step_trail_px,2),
                        "trail_mode":_cfg["trail_mode"],"trade_trail":trade_trail,"trail_active":trail_active,"trail_step_pct":_cfg["trail_step_pct"],
                        "sl_source":sl_source,"exit_reason":reason,
                        "target_px":round(target_px,2),"target_pct":target_pct})
                    pills.append({"t":ts,"txt":f"{tag} @ ₹{ex_px:.2f} ({pts:+.1f})","clr":"#16a34a" if pts>=0 else "#dc2626"})
                markers.append({"idx":i,"px":round(ex_px,2),"lbl":f"✖ {pts:+.0f}","clr":"#eab308","above":True,"leg":"ce" if active_dir==1 else "pe","other_px":round(other_px,2),"entry":entry_px,"sl":sl_px,"t":ts})
                active_dir=0; trade_trail=False; trail_active=False; step_trail_px=0.0
                continue
        if active_dir!=0: prev_held_ts=pt.get("ce_ts",0) if active_dir==1 else pt.get("pe_ts",0)
        # --- entry: first bar of an ALIGNED fresh cross+dot event ---
        # No cooldown / no lock / no at-start / no retest recross.
        # Full-day simulation for history. Phase = replay (before
        # start_hm) or live (from start_hm); each phase has its own
        # budget, so replay history never eats the live budget.
        if active_dir==0 and confirmed and sess_ok and i>=1 and _aligned_fresh:
            _replay_phase = mins<st_mins
            _phase_closed=[t for t in closed if bool(t.get("replay"))==_replay_phase]
            _phase_trades=replay_trades if _replay_phase else trades_cnt
            consec=0
            for t in reversed(_phase_closed):
                if t["pts"]<=0: consec+=1
                else: break
            _max_phase=_cfg["max_trades_history"] if _replay_phase else _cfg["max_trades_live"]
            # replay/history: only configurable count cap (0=unlimited), continue till entry_until.
            # live: count cap + 2-loss + -2500 risk separate.
            risk_ok=(_max_phase==0 or _phase_trades<_max_phase) and (_replay_phase or (consec<2 and sum(t["rs"] for t in _phase_closed)>-2500))
            want=_adir
            if _guard_blocked: want=0  # wrong-strike parity only; POC never blocks
            if risk_ok and want!=0:
                target_pct=_next_target_pct(_cfg, pt["range_bound"], _phase_trades)
                if want==1:
                    entry_px=cc; sl_px,sl_source=_simple_sl(cc,ce_l_h,_cfg["sl_pct"]); side="CALL"
                else:
                    entry_px=pc; sl_px,sl_source=_simple_sl(pc,pe_l_h,_cfg["sl_pct"]); side="PUT"
                if 0<sl_px<entry_px:
                    init_sl_px=sl_px
                    trade_trail=bool(_cfg["trail_mode"]=="trend")
                    # Trend+0: target_px=entry, trail ON immediately.
                    # Fixed+0: target_px=0, no target exit (manual).
                    target_px=round(entry_px*(1+target_pct/100.0),2) if (trade_trail or target_pct>0) else 0.0
                    trail_active=bool(trade_trail and target_pct<=0); step_trail_px=0.0
                    prev_held_ts=pt.get("ce_ts",0) if want==1 else pt.get("pe_ts",0)
                    active_dir=want; hist_trades+=1
                    if _replay_phase: replay_trades+=1
                    else: trades_cnt+=1
                    peak_px=entry_px; entry_t=ts; entry_idx=i; entry_mins=mins
                    swing_low_px=swing_sl_px=0.0
                    lbl="STRONG CE BUY" if want==1 else "STRONG PE BUY"
                    pills.append({"t":ts,"txt":f"▲ {lbl} ₹{entry_px:.2f} | {'Trail ON (target 0%)' if (trade_trail and target_pct<=0) else ('Trail@'+format(target_pct,'g')+'% ₹'+format(target_px,'.2f') if trade_trail else ('Target OFF (0%, manual)' if target_pct<=0 else 'Target '+format(target_pct,'g')+'% ₹'+format(target_px,'.2f')))} | SL ₹{sl_px:.2f} ({sl_source})","clr":"#059669" if want==1 else "#dc2626"})
                    markers.append({"idx":i,"px":entry_px,"lbl":f"▲ {'CE' if want==1 else 'PE'} STRONG","clr":"#059669" if want==1 else "#dc2626","above":True,"leg":"ce" if want==1 else "pe","other_px":round(pc if want==1 else cc,2),"entry":entry_px,"sl":sl_px,"t":ts,"ts_val":pt.get("ce_ts",0) if want==1 else pt.get("pe_ts",0),"cross_age":pt.get("ce_cross_age",999) if want==1 else pt.get("pe_cross_age",999),"ts_cross_age":pt.get("ce_ts_cross_age",999) if want==1 else pt.get("pe_ts_cross_age",999),"aligned_kind":pt.get("aligned_kind","")})
    last_b=bars[-1]; last_pt=series[-1] if series else {}
    open_pts=round((float(last_b["cc"]) if active_dir==1 else float(last_b["pc"]))-entry_px,2) if active_dir else 0.0
    if active_dir:
        peak_px=max(peak_px,float(last_b.get("ch",last_b["cc"]) if active_dir==1 else last_b.get("ph",last_b["pc"])))
        if trade_trail and peak_px>=target_px>0:
            trail_active=True; step_trail_px=max(step_trail_px,_trend_trail_sl(entry_px,peak_px,_cfg["trail_step_pct"]))
            if step_trail_px>sl_px: sl_px=step_trail_px; sl_source=f"trend_trail_{_cfg['trail_step_pct']:g}pct"
    locked_pts=round(sl_px-entry_px,2) if active_dir else 0.0
    if active_dir==1:
        st_txt=f"🔥 STRONG CE BUY @ ₹{entry_px:.2f} ({open_pts:+.1f}p) | {'TREND TRAIL ON' if trail_active else ('Trail@'+format(target_pct,'g')+'% ₹'+format(target_px,'.2f') if trade_trail else 'Target '+format(target_pct,'g')+'% ₹'+format(target_px,'.2f'))} | SL ₹{sl_px:.2f} ({sl_source})"
        st_bg="#059669"
    elif active_dir==-1:
        st_txt=f"🔥 STRONG PE BUY @ ₹{entry_px:.2f} ({open_pts:+.1f}p) | {'TREND TRAIL ON' if trail_active else ('Trail@'+format(target_pct,'g')+'% ₹'+format(target_px,'.2f') if trade_trail else 'Target '+format(target_pct,'g')+'% ₹'+format(target_px,'.2f'))} | SL ₹{sl_px:.2f} ({sl_source})"
        st_bg="#dc2626"
    else:
        nxt=_next_target_pct(_cfg, last_pt.get("range_bound"), trades_cnt)
        st_txt=(f"⏸ WAIT [{_guard_reason}] · Live ({trades_cnt}/{'∞' if _cfg['max_trades_live']==0 else _cfg['max_trades_live']}) · History {hist_trades} trades" if _guard_blocked else
                f"⏸ WAIT [SIMPLE: Aligned cross/open/TS-dot + TS>0 · {'Trend trail '+format(_cfg['trail_step_pct'],'g')+'% steps, every trade' if _cfg['trail_mode']=='trend' else 'Fixed target'} · Target {nxt:g}%{' (trail ON from entry)' if (_cfg['trail_mode']=='trend' and nxt==0) else (' (OFF/manual)' if nxt==0 else '')} · SL {_cfg['sl_pct']:g}% · Entry till {_cfg['entry_until']}] · Live ({trades_cnt}/{'∞' if _cfg['max_trades_live']==0 else _cfg['max_trades_live']}) · History {hist_trades}/{'∞' if _cfg['max_trades_history']==0 else _cfg['max_trades_history']} trades")
        st_bg="#334155"
    realized=round(sum(t["pts"] for t in closed),2); net_pts=round(realized+open_pts,2)
    hist=list(reversed(closed))
    if active_dir:
        hist.insert(0,{"in_t":entry_t,"out_t":"OPEN","side":side,"replay":bool(entry_mins<st_mins),"sl_px":round(sl_px,2),
            "sl_p":round(sl_px-entry_px,1),"in_px":entry_px,
            "out_px":round(float(last_b["cc"] if active_dir==1 else last_b["pc"]),2),
            "pts":open_pts,"rs":round(open_pts*lot_qty,0),"tag":"🟢 RUNNING",
            "peak":round(peak_px,2),"trail_sl":round(sl_px,2),"locked_pts":locked_pts,
            "locked_rs":round(locked_pts*lot_qty,0),"swing_low":swing_low_px,"swing_sl":swing_sl_px,
            "step_trail_sl":round(step_trail_px,2),"trail_mode":_cfg["trail_mode"],"trade_trail":trade_trail,"trail_active":trail_active,"trail_step_pct":_cfg["trail_step_pct"],"sl_source":sl_source,"exit_reason":"",
            "target_px":round(target_px,2),"target_pct":target_pct})
    _live_closed=[t for t in closed if not t.get("replay")]
    _live_realized=round(sum(t["pts"] for t in _live_closed),2)
    _open_live_pts=open_pts if (active_dir and entry_mins>=st_mins) else 0.0
    pnl_obj={"net_pts":net_pts,"net_rs":round(net_pts*lot_qty,0),
        "wins":sum(1 for t in closed if t["pts"]>0),"losses":sum(1 for t in closed if t["pts"]<=0),
        "open_pts":open_pts,"open_rs":round(open_pts*lot_qty,0),"history":hist,
        "realized_pts":realized,"live_realized_pts":_live_realized,
        "live_history":[t for t in hist if not t.get("replay")],
        "live_net_pts":round(_live_realized+_open_live_pts,2),
        "live_net_rs":round((_live_realized+_open_live_pts)*lot_qty,0),
        "live_trades":trades_cnt,"replay_trades":replay_trades,"max_trades_history":_cfg["max_trades_history"],"max_trades_live":_cfg["max_trades_live"],"entry_until":_cfg["entry_until"],
        "history_trades":hist_trades,"history_from":"09:15","live_from":st_hm,
        "poc_guard":_pguard,"parity_guard":_parity_g,"guard_blocked":_guard_blocked,
        "guard_reason":_guard_reason,"data_context":context or _data_ctx(),
        "open_replay":bool(active_dir and entry_mins<st_mins)}
    _locked_pct=max(0.0,(step_trail_px/entry_px-1.0)*100.0) if (active_dir and entry_px>0 and step_trail_px>0) else 0.0
    _trail_next_sl=round(entry_px*(1.0+(_locked_pct+_cfg['trail_step_pct'])/100.0),2) if (active_dir and trail_active) else 0.0
    _trail_next_peak=round(entry_px*(1.0+(_locked_pct+2*_cfg['trail_step_pct'])/100.0),2) if (active_dir and trail_active) else (round(target_px,2) if (active_dir and trade_trail) else 0.0)
    sig_obj={"status":st_txt,"bg":st_bg,"dir":active_dir,"trades":trades_cnt,"history_trades":hist_trades,"replay_trades":replay_trades,"entry_replay":bool(active_dir and entry_mins<st_mins),
        "entry":round(entry_px,2),"sl":round(sl_px,2),"sl_pts":round(sl_px-entry_px,1) if active_dir else 0.0,
        "peak":round(peak_px,2),"side":side,"time":entry_t,
        "target_px":round(target_px,2) if active_dir else 0.0,"target_pct":target_pct if active_dir else 0.0,
        "trail_sl":round(sl_px,2) if active_dir else 0.0,"swing_low":swing_low_px,"swing_sl":swing_sl_px,
        "step_trail_sl":round(step_trail_px,2) if active_dir else 0.0,"trail_mode":_cfg["trail_mode"],"trade_trail":bool(active_dir and trade_trail),"trail_active":bool(active_dir and trail_active),"trail_step_pct":_cfg["trail_step_pct"],"sl_source":sl_source if active_dir else "",
        "exit_reason":last_exit_reason,"last_exit_reason":last_exit_reason,"swing_display_only":False,
        "smi_hold":False,"smi_strong_dir":0,"smi_label":"WAIT","profit_trail_active":bool(active_dir and trail_active),
        "locked_pts":locked_pts,"locked_rs":round(locked_pts*lot_qty,0),
        "trail_next_step_sl":_trail_next_sl,"trail_next_peak":_trail_next_peak,
        "trail_rule":f"Aligned fresh cross / opening dominance / held-above TS dot + TS>0, no cooldown/lock; {'trend trail '+format(_cfg['trail_step_pct'],'g')+'% SL steps after '+format(_cfg['target_pct'],'g')+'%'+(' (0 = ON from entry)' if _cfg['target_pct']==0 else '')+' on every trade, exit TS cross down/price cross back/trail SL' if _cfg['trail_mode']=='trend' else 'fixed target '+format(_cfg['target_pct'],'g')+'% (range/2nd '+format(_cfg['target_pct_small'],'g')+'%; 0 = no target exit)'}, SL {_cfg['sl_pct']:g}%, entries till {_cfg['entry_until']}",
        "simple_config":_cfg,"manual_poc":_manual_poc(),
        "peak_profit_pts":round(peak_px-entry_px,2) if active_dir else 0.0,
        "ce_mid":0.0,"pe_mid":0.0,"orb_tgts":[round(target_px,2)] if active_dir else [],
        "ce_vwap":last_pt.get("ce_vwap",0.0),"pe_vwap":last_pt.get("pe_vwap",0.0),
        "ce_ts":round(last_pt.get("ce_ts",0),0),"pe_ts":round(last_pt.get("pe_ts",0),0),
        "simple_strong_dir":0 if _guard_blocked else last_pt.get("aligned_dir",0),
        "poc_guard":_pguard,"parity_guard":_parity_g,"guard_blocked":_guard_blocked,
        "guard_reason":_guard_reason,"data_context":context or _data_ctx(),
        "pills":list(reversed(pills)),"markers":markers}
    return sig_obj,pnl_obj


def load_chain_and_bars(idx_name, req_exp="", req_strike=0, reset_rotation=True):
    api = dhan_client["api"]
    if not api:
        return
    try:
        with lock:
            state["last_update"] = f"Loading {idx_name} chain..."
        cfg = INDEX_CFG[idx_name]
        now_ist = datetime.now(IST)
        under_id = int(cfg["spot_id"])
        today_iso = now_ist.strftime("%Y-%m-%d")
        valid_exps = _expiry_cache.get((idx_name, today_iso))
        if not valid_exps:
            exp_resp = api.expiry_list(under_security_id=under_id, under_exchange_segment=cfg["idx_exch"])
            raw_exps = exp_resp.get("data", dict()).get("data", list()) if isinstance(exp_resp, dict) else list()
            valid_exps = sorted([e for e in raw_exps if isinstance(e, str) and e >= today_iso])[:6] or ["2026-12-29"]
            _expiry_cache.clear(); _expiry_cache[(idx_name, today_iso)] = valid_exps
        if req_exp and req_exp not in valid_exps and idx_name==state.get("index"):
            _msg=f"EXPIRY BLOCKED: requested {req_exp} not in Dhan list for {idx_name} - header/data unchanged, no trades"
            with lock:
                state["data_warning"]=_msg; state["stopped"]=True; state["auto_trade"]=False
                state["last_update"]=_msg[:80]; log_order("⚠️ "+_msg)
            return
        chosen_exp = req_exp if req_exp in valid_exps else valid_exps[0]
        _exp_warn = ""

        oc_resp = api.option_chain(under_security_id=under_id, under_exchange_segment=cfg["idx_exch"], expiry=chosen_exp)
        oc_data = oc_resp.get("data", dict()).get("data", dict()) if isinstance(oc_resp, dict) else dict()
        spot = float(oc_data.get("last_price", 0) or 0) or (25300.0 if idx_name == "NIFTY" else 82300.0)
        atm = int(round(spot / cfg["step"]) * cfg["step"])
        s_map = dict()
        for st_k, legs in oc_data.get("oc", dict()).items():
            try:
                st_i = int(round(float(st_k)))
                c_id = int(legs.get("ce", dict()).get("security_id", 0) or 0)
                p_id = int(legs.get("pe", dict()).get("security_id", 0) or 0)
                if c_id > 0 and p_id > 0:
                    s_map[str(st_i)] = {
                        "ce_id": c_id, "pe_id": p_id,
                        "ce_ltp": float(legs.get("ce", dict()).get("last_price", 0) or 0),
                        "pe_ltp": float(legs.get("pe", dict()).get("last_price", 0) or 0),
                        "ce_open": float((legs.get("ce", dict()).get("ohlc", dict()) or dict()).get("open", 0) or 0),
                        "pe_open": float((legs.get("pe", dict()).get("ohlc", dict()) or dict()).get("open", 0) or 0),
                    }
            except Exception:
                pass
        all_k = sorted([int(k) for k in s_map.keys()])
        strikes = [k for k in all_k if abs(k - atm) <= cfg["step"] * 10] or all_k[:21]
        if req_strike and str(int(req_strike)) not in s_map and idx_name==state.get("index"):
            # Wrong strike: BLOCK. Never silently trade ATM/other strike
            # under the requested header (31 Dec signal mismatch).
            _msg=f"STRIKE BLOCKED: requested {int(req_strike)} not in {idx_name} {chosen_exp} chain - header/data unchanged, no trades"
            with lock:
                state["data_warning"]=_msg; state["stopped"]=True; state["auto_trade"]=False
                state["last_update"]=_msg[:80]; log_order("⚠️ "+_msg)
            return
        if req_strike and str(int(req_strike)) in s_map and int(req_strike) not in strikes:
            strikes=sorted(strikes+[int(req_strike)])
        sel_st = int(req_strike) if req_strike and str(int(req_strike)) in s_map else (atm if atm in strikes else (strikes[len(strikes) // 2] if strikes else atm))
        _st_warn = ""

        with lock:
            state["index"] = idx_name
            state["spot"] = spot
            state["atm"] = atm
            state["expiries"] = valid_exps
            state["selected_exp"] = chosen_exp
            state["strikes"] = strikes
            state["strike_map"] = s_map
            _prev_ctx=state.get("data_context") or {}
            state["selected_strike"] = sel_st
            _manual_poc_restore(idx_name, sel_st, chosen_exp)
            if not (_prev_ctx.get("index")==idx_name and int(_prev_ctx.get("strike",0) or 0)==sel_st
                    and _prev_ctx.get("exp")==chosen_exp and not _prev_ctx.get("pending")):
                _clear_stale_data(f"LOADING {idx_name} {sel_st} {chosen_exp} - old strike data cleared",
                                  _data_ctx(idx_name,sel_st,chosen_exp,pending=True))
            state["base_strike"] = sel_st; state["base_spot"] = spot
            state["data_warning"] = " | ".join([x for x in (_exp_warn,_st_warn) if x])
            state["stopped"] = True
            state["auto_trade"] = False
            # preserve start_hm set by strike/index switch (new session);
            # default 09:15 only when never set / explicit reset
            if reset_rotation:
                state["strike_trade_count"] = 0
                state["next_prod"] = "INTRA"

        schedule_refresh(force=True)  # single-flight; START unblocks when it lands
    except Exception as e:
        with lock:
            state["last_update"] = f"Err: {str(e)[:35]}"


def apply_live_pnl(sig, pnl, ce_live, pe_live, lot_qty):
    """Live P/L overlay from quote LTP (not 1m candle close).
    Updates open/net P/L, banner pts and OPEN history row in place.
    Realized pts = net - open is invariant under this overlay."""
    try:
        d = int(sig.get("dir", 0) or 0); entry = float(sig.get("entry", 0) or 0)
        if d == 0 or entry <= 0 or lot_qty <= 0:
            sig["open_pts"] = 0.0; sig["open_rs"] = 0.0
            return sig, pnl
        ltp = float(ce_live if d == 1 else pe_live)
        if ltp <= 0:
            return sig, pnl
        realized = round(float(pnl.get("net_pts",0) or 0) - float(pnl.get("open_pts",0) or 0), 2)
        open_pts = round(ltp - entry, 2)
        net_pts = round(realized + open_pts, 2)
        pnl["open_pts"] = open_pts; pnl["open_rs"] = round(open_pts*lot_qty,0)
        pnl["net_pts"] = net_pts; pnl["net_rs"] = round(net_pts*lot_qty,0)
        _lr = float(pnl.get("live_realized_pts", realized if not pnl.get("open_replay") else 0.0) or 0.0)
        _lo = 0.0 if pnl.get("open_replay") else open_pts
        pnl["live_net_pts"] = round(_lr+_lo,2); pnl["live_net_rs"] = round((_lr+_lo)*lot_qty,0)
        pnl["realized_pts"] = realized; pnl["live_ltp"] = round(ltp,2)
        sig["open_pts"] = open_pts; sig["open_rs"] = pnl["open_rs"]
        sig["live_ltp"] = round(ltp,2)
        sig["peak"] = round(max(float(sig.get("peak",0) or 0), ltp),2)
        sig["peak_profit_pts"] = round(sig["peak"]-entry,2)
        sig["status"] = re.sub(r"\([+-]?\d+\.\d+p\)", f"({open_pts:+.1f}p)", str(sig.get("status","")), count=1)
        for row in pnl.get("history",[]):
            if row.get("out_t") == "OPEN":
                row["out_px"] = round(ltp,2); row["pts"] = open_pts
                row["rs"] = round(open_pts*lot_qty,0); row["peak"] = sig["peak"]
                break
    except Exception:
        pass
    return sig, pnl

def fast_quote_worker():
    """1s quote-only poll: live LTP + open P/L between full candle refreshes."""
    while True:
        try:
            api = dhan_client["api"]
            if api:
                with lock:
                    idx = state["index"]; sel = str(state["selected_strike"])
                    _fq_ctx=_data_ctx(idx,int(sel or 0),state.get("selected_exp",""))
                    pair = dict(state["strike_map"].get(sel, {}))
                    stopped = state["stopped"]
                    lots = state["sensex_lots"] if idx=="SENSEX" else state["nifty_lots"]
                    if state.get("auto_trade"): lots = 1
                cfg = INDEX_CFG[idx]
                if pair.get("ce_id") and pair.get("pe_id"):
                    raw_q = api.quote_data(securities={cfg["idx_exch"]:[int(cfg["spot_id"])], cfg["seg"]:[int(pair["ce_id"]), int(pair["pe_id"])]})
                    q = raw_q.get("data",{}).get("data",{}) if isinstance(raw_q,dict) and isinstance(raw_q.get("data"),dict) else {}
                    ce_live = float(q.get(cfg["seg"],{}).get(str(pair["ce_id"]),{}).get("last_price",0) or 0)
                    pe_live = float(q.get(cfg["seg"],{}).get(str(pair["pe_id"]),{}).get("last_price",0) or 0)
                    sp_live = float(q.get(cfg["idx_exch"],{}).get(cfg["spot_id"],{}).get("last_price",0) or 0)
                    if ce_live>0 or pe_live>0:
                        with lock:
                            if not _ctx_matches(_fq_ctx):
                                raise RuntimeError("stale quote for old strike discarded")
                            if ce_live>0: state["ce_ltp"]=ce_live
                            if pe_live>0: state["pe_ltp"]=pe_live
                            if sp_live>0: state["spot"]=sp_live
                            state["ce_ltp_colour"]="green" if state.get("ce_open",0)>state["ce_ltp"] else "red"
                            state["pe_ltp_colour"]="green" if state.get("pe_open",0)>state["pe_ltp"] else "red"
                            if not stopped:
                                apply_live_pnl(state["sig"], state["pnl"], state["ce_ltp"], state["pe_ltp"], lots*cfg["lot"])
                                state["risk"]["net_rs"]=state["pnl"].get("live_net_rs",0.0)
                            state["last_update"]=datetime.now(IST).strftime("%H:%M:%S IST (STOPPED)" if stopped else "%H:%M:%S IST (RUNNING)")
        except Exception:
            pass
        time.sleep(1.0)

def refresh_bars_and_signals():
    api = dhan_client["api"]
    with lock:
        idx = state["index"]
        cfg = INDEX_CFG[idx]
        sel = str(state["selected_strike"])
        _ctx=_data_ctx(idx,int(sel or 0),state.get("selected_exp",""))
        s_map = dict(state["strike_map"])
        active_lots = state["sensex_lots"] if idx == "SENSEX" else state["nifty_lots"]
        if state.get("auto_trade"):
            active_lots = 1  # automatic = 1 lot forced (manual lots separate)
        lot_qty = active_lots * cfg["lot"]
        o_hr, o_min, o_per = int(state["orb_hr"]), int(state["orb_min"]), int(state["orb_period"])
    if not api or sel not in s_map:
        return
    pair = s_map[sel]
    _t0 = time.time()
    now_ist = datetime.now(IST)
    d_str = now_ist.strftime("%Y-%m-%d")
    t_dt = now_ist.strftime("%Y-%m-%d %H:%M:%S")
    # Incremental: full day only first load / context change; after
    # that fetch last ~3 min and merge into cached full-day bars.
    _cache_key = f"{idx}:{sel}:{state.get('selected_exp','')}:{d_str}"
    _cached = list(_bars_cache["bars"]) if _bars_cache.get("key") == _cache_key else []
    _incr = bool(_cached) and _cached[-1]["t"] >= (now_ist - timedelta(minutes=10)).strftime("%H:%M")
    if _incr:
        _from = datetime.strptime(_cached[-1]["t"], "%H:%M") - timedelta(minutes=2)
        f_dt = f"{d_str} {_from.strftime('%H:%M')}:00"
    else:
        f_dt = f"{d_str} 09:15:00"
    # CE + PE + quote in parallel (was 3 sequential Dhan calls).
    with ThreadPoolExecutor(max_workers=3) as _ex:
        _f_ce = _ex.submit(api.intraday_minute_data, str(pair["ce_id"]), cfg["seg"], "OPTIDX", f_dt, t_dt)
        _f_pe = _ex.submit(api.intraday_minute_data, str(pair["pe_id"]), cfg["seg"], "OPTIDX", f_dt, t_dt)
        _f_q = _ex.submit(api.quote_data, securities={cfg["idx_exch"]: [int(cfg["spot_id"])], cfg["seg"]: [int(pair["ce_id"]), int(pair["pe_id"])]})
        raw_ce, raw_pe, raw_q = _f_ce.result(), _f_pe.result(), _f_q.result()
    _load_timing.update({"fetch_ms": int((time.time()-_t0)*1000), "incremental": _incr, "from": f_dt[11:16]})
    ce_r = raw_ce.get("data", dict()) if isinstance(raw_ce, dict) and isinstance(raw_ce.get("data"), dict) else dict()
    pe_r = raw_pe.get("data", dict()) if isinstance(raw_pe, dict) and isinstance(raw_pe.get("data"), dict) else dict()

    # Align CE/PE by TIMESTAMP (31 Dec Sensex mismatch investigation:
    # index-by-index pairing corrupts bars if one leg misses a minute).
    def _by_ts(r):
        out={}
        for i in range(len(r.get("close",list()))):
            try:
                dt_b=datetime.fromtimestamp(r["timestamp"][i],tz=IST)
                if dt_b.strftime("%Y-%m-%d")!=d_str: continue
                out[dt_b.strftime("%H:%M")]=(float(r["open"][i]),float(r["high"][i]),float(r["low"][i]),float(r["close"][i]),float(r["volume"][i] or 1))
            except Exception: pass
        return out
    _ce_by,_pe_by=_by_ts(ce_r),_by_ts(pe_r)
    _fresh={}
    for ts in sorted(set(_ce_by)&set(_pe_by)):
        co,ch,cl,cc,cv=_ce_by[ts]; po,ph,pl,pc,pv=_pe_by[ts]
        _fresh[ts]={"t":ts,"co":co,"ch":ch,"cl":cl,"cc":cc,"cv":cv,"po":po,"ph":ph,"pl":pl,"pc":pc,"pv":pv,"ce_ts":0.0,"pe_ts":0.0}
    if _incr and _fresh:
        _merged={b["t"]: b for b in _cached}; _merged.update(_fresh)
        bars=[_merged[ts] for ts in sorted(_merged)]
    else:
        bars=[_fresh[ts] for ts in sorted(_fresh)]
    if bars:
        _bars_cache["key"]=_cache_key; _bars_cache["bars"]=list(bars)
    q = raw_q.get("data", dict()).get("data", dict()) if isinstance(raw_q, dict) and isinstance(raw_q.get("data"), dict) else dict()
    
    sp_live = float(q.get(cfg["idx_exch"], dict()).get(cfg["spot_id"], dict()).get("last_price", 0) or state["spot"])
    _ce_q = q.get(cfg["seg"], dict()).get(str(pair["ce_id"]), dict())
    _pe_q = q.get(cfg["seg"], dict()).get(str(pair["pe_id"]), dict())
    ce_live = float(_ce_q.get("last_price", 0) or (bars[-1]["cc"] if bars else pair["ce_ltp"]))
    pe_live = float(_pe_q.get("last_price", 0) or (bars[-1]["pc"] if bars else pair["pe_ltp"]))
    # Tick profile from existing quote poll (no extra API calls)
    _tick_key = f"{idx}:{sel}:{state.get('selected_exp','')}:{d_str}"
    _hm = now_ist.strftime("%H:%M")
    _ce_cum, _ce_ltq = _quote_volume(_ce_q)
    _pe_cum, _pe_ltq = _quote_volume(_pe_q)
    _tick_update(_tick_key, "ce", ce_live, _ce_cum, _ce_ltq, _hm)
    _tick_update(_tick_key, "pe", pe_live, _pe_cum, _pe_ltq, _hm)
    _tick_snap = _tick_snapshot()

    now_mins = now_ist.hour * 60 + now_ist.minute
    o_start = o_hr * 60 + o_min
    o_end = o_start + o_per
    w_key = f"{state['selected_exp']}:{o_hr}:{o_min}:{o_per}"

    with lock:
        lo = state["live_orb"]
        if lo["date"] != d_str or lo["strike"] != int(sel) or lo.get("win_key") != w_key:
            state["live_orb"] = {"date": d_str, "strike": int(sel), "win_key": w_key, "ce_hi": 0.0, "ce_lo": 0.0, "pe_hi": 0.0, "pe_lo": 0.0}
            lo = state["live_orb"]
        if o_start <= now_mins < o_end:
            if ce_live > 0:
                lo["ce_hi"] = ce_live if lo["ce_hi"] == 0 else max(lo["ce_hi"], ce_live)
                lo["ce_lo"] = ce_live if lo["ce_lo"] == 0 else min(lo["ce_lo"], ce_live)
            if pe_live > 0:
                lo["pe_hi"] = pe_live if lo["pe_hi"] == 0 else max(lo["pe_hi"], pe_live)
                lo["pe_lo"] = pe_live if lo["pe_lo"] == 0 else min(lo["pe_lo"], pe_live)
    cur_hm = now_ist.strftime("%H:%M")
    if bars:
        if bars[-1]["t"] == cur_hm:
            bars[-1]["cc"] = ce_live; bars[-1]["ch"] = max(bars[-1]["ch"], ce_live); bars[-1]["cl"] = min(bars[-1]["cl"], ce_live)
            bars[-1]["pc"] = pe_live; bars[-1]["ph"] = max(bars[-1]["ph"], pe_live); bars[-1]["pl"] = min(bars[-1]["pl"], pe_live)
        else:
            bars.append({"t": cur_hm, "co": ce_live, "ch": ce_live, "cl": ce_live, "cc": ce_live, "cv": 1, "po": pe_live, "ph": pe_live, "pl": pe_live, "pc": pe_live, "pv": 1, "ce_ts": 0.0, "pe_ts": 0.0})

    sig, pnl = evaluate_priority_signals(bars, idx == "SENSEX", lot_qty,
                                         spot=sp_live, strike=int(sel), step=cfg["step"], context=_ctx)
    # Phase 1 indicators (display/state only; no order-logic use).
    _cpr_manual = state.get("cpr_prev", {}) or {}
    if not state.get("ui_config",{}).get("show_cpr", False):
        _cpr = compute_cpr(spot=sp_live)
    elif float(_cpr_manual.get("high",0) or 0)>0:
        _cpr = compute_cpr(_cpr_manual.get("high"),_cpr_manual.get("low"),_cpr_manual.get("close"),sp_live,source="manual")
    else:
        _prev = _fetch_prev_day_ohlc(api, idx, cfg)
        _cpr = compute_cpr(_prev[0],_prev[1],_prev[2],sp_live,source=_prev[3]) if _prev else compute_cpr(spot=sp_live)
    phase1 = compute_phase1(bars, s_map, int(sel), cfg["step"], sp_live,
                            float(state.get("zone_res", 0) or 0),
                            float(state.get("zone_sup", 0) or 0),
                            context_key=f"{idx}:{sel}:{state.get('selected_exp','')}:{d_str}", tick_profile=_tick_snap,
                            smi_enabled=bool(state.get("ui_config",{}).get("show_smi", False)), cpr=_cpr,
                            simple_cfg=state.get("simple_config"),
                            manual_poc=state.get("manual_poc"))
    phase1["data_context"]=_ctx
    chart = [{
        "t": b["t"],
        "co": round(b["co"], 2), "ch": round(b["ch"], 2), "cl": round(b["cl"], 2), "ce": round(b["cc"], 2),
        "po": round(b["po"], 2), "ph": round(b["ph"], 2), "pl": round(b["pl"], 2), "pe": round(b["pc"], 2),
        "ce_ts": b.get("ce_ts", 0.0), "pe_ts": b.get("pe_ts", 0.0), "ce_ts_dot": bool(b.get("ce_ts_dot")), "pe_ts_dot": bool(b.get("pe_ts_dot")),
        "ce_str": b.get("ce_str",0.0), "pe_str": b.get("pe_str",0.0),
        "gamma_ce": b.get("gamma_ce",0.0), "gamma_pe": b.get("gamma_pe",0.0),
        "cv": b.get("cv",0), "pv": b.get("pv",0)
    } for b in bars]

    apply_live_pnl(sig, pnl, ce_live, pe_live, lot_qty)
    if state["stopped"]:
        # STOP locks live trading only; full-day history/P&L stays
        # visible for testing (31 Dec: previous trades disappeared).
        sig["status"] = f"🛑 STOPPED [{idx} {sel}] · CLICK ▶️ START TO BEGIN · History {pnl.get('history_trades',0)} trades"
        sig["bg"] = "#991b1b"
        sig["dir"] = 0
    else:
        _pfx = f"[{idx} {sel}] "
        _st = str(sig.get("status", ""))
        while _st.startswith(_pfx):
            _st = _st[len(_pfx):].lstrip()
        sig["status"] = _pfx + _st

    z_msg = ""
    zr, zs = float(state.get("zone_res", 0) or 0), float(state.get("zone_sup", 0) or 0)
    z_tol = 40.0 if idx == "SENSEX" else 15.0
    if zr > 0 and abs(sp_live - zr) <= z_tol:
        z_msg = f"🚨 ZONALEDGE RESISTANCE ZONE HIT: {idx} {sp_live:.1f} near {zr:.1f}"
    elif zs > 0 and abs(sp_live - zs) <= z_tol:
        z_msg = f"🚨 ZONALEDGE SUPPORT ZONE HIT: {idx} {sp_live:.1f} near {zs:.1f}"

    with lock:
        if not _ctx_matches(_ctx):
            return  # strike/index/exp changed during fetch: old data must not overwrite new header
        state["data_context"]=_ctx
        state["spot"] = sp_live
        state["ce_ltp"] = ce_live
        state["pe_ltp"] = pe_live
        _ce_open = float(bars[0]["co"]) if bars else 0.0
        _pe_open = float(bars[0]["po"]) if bars else 0.0
        state["ce_open"] = round(_ce_open, 2); state["pe_open"] = round(_pe_open, 2)
        # Ramesh rule: opening price > LTP = GREEN, else RED
        state["ce_ltp_colour"] = "green" if _ce_open > ce_live else "red"
        state["pe_ltp_colour"] = "green" if _pe_open > pe_live else "red"
        if isinstance(phase1, dict):
            phase1.setdefault("legs", {}).update({"ce_open": round(_ce_open,2), "pe_open": round(_pe_open,2),
                "ce_ltp_colour": state["ce_ltp_colour"], "pe_ltp_colour": state["pe_ltp_colour"]})
        state["chart"] = chart
        state["sig"] = sig
        state["pnl"] = pnl
        state["phase1"] = phase1
        _dq=(phase1.get("data_quality",{}) or {}).get("warning","") if isinstance(phase1,dict) else ""
        state["data_warning"]=_dq  # fresh only; stale warnings never accumulate
        state["zone_alert"] = z_msg
        state["trades_today"] = sig["trades"]
        _hist=[t for t in pnl.get("live_history",[]) if t.get("out_t")!="OPEN"]
        _cl=0
        for _t in _hist:
            if _t.get("pts",0)<=0: _cl+=1
            else: break
        _reason=""
        if sig["trades"]>=3: _reason="max 3 trades/day reached"
        elif _cl>=2: _reason="2 consecutive losses - stop"
        elif pnl.get("live_net_rs",0)<=-2500: _reason="daily loss -2500 kill switch"
        state["risk"].update({"blocked":bool(_reason),"reason":_reason,
            "consecutive_losses":_cl,"net_rs":pnl.get("live_net_rs",0.0),
            "trades_today":sig["trades"]})
        state["last_update"] = now_ist.strftime("%H:%M:%S IST (STOPPED)" if state["stopped"] else "%H:%M:%S IST (RUNNING)")
        _load_timing["total_ms"]=int((time.time()-_t0)*1000); _load_timing["bars"]=len(bars)
        state["load_timing"]=dict(_load_timing)
        auto_on = state["auto_trade"]
        pos = state["live_pos"]
        is_stopped = state["stopped"]
        auto_st_on = state["auto_strike"]

    live_atm = int(round(sp_live / cfg["step"]) * cfg["step"])
    _shift_thresh = 500 if idx == "SENSEX" else 150
    _base = int(state.get("base_strike") or int(sel))
    if auto_st_on and not is_stopped and not pos and str(live_atm) in s_map and abs(sp_live - _base) >= _shift_thresh and live_atm != int(sel):
        with lock:
            _manual_poc_save_current()  # old strike key FIRST (was saved under new strike)
            state["selected_strike"] = live_atm
            state["start_hm"] = datetime.now(IST).strftime("%H:%M")  # live budget fresh; history = full-day replay of new strike
            _manual_poc_restore(idx, live_atm, state.get("selected_exp",""))
            _clear_stale_data(f"STRIKE SHIFT {sel} -> {live_atm}: enter manual POC for {live_atm}, old data cleared",
                              _data_ctx(idx,live_atm,state.get("selected_exp",""),pending=True))
            state["base_strike"] = live_atm; state["base_spot"] = sp_live
            state["strike_trade_count"] = 0
            state["next_prod"] = "INTRA"
            log_order(f"🔄 {_shift_thresh}+ MOVE ({sp_live:.1f}) -> STRIKE SHIFT {sel} -> {live_atm}")

    _order_ctx_ok=_ctx_matches(_ctx) and not sig.get("guard_blocked")
    if auto_on and not is_stopped and _order_ctx_ok:
        want_dir = sig["dir"]
        if pos and (want_dir == 0 or (want_dir == 1 and pos["side"] == "PUT") or (want_dir == -1 and pos["side"] == "CALL")):
            if place_dhan_mkt("S", pos["sec_id"], pos["qty"], cfg["exch_str"], pos["prod"], f"EXIT {pos['side']}"):
                with lock:
                    closed_side = pos["side"]
                    state["live_pos"] = None
                    pos = None
                    state["strike_trade_count"] += 1
                    st_cnt = state["strike_trade_count"]
                    if st_cnt == 1:
                        state["next_prod"] = "MARGIN"
                        log_order(f"🔄 1/2 DONE ON {sel} -> NEXT ORDER NORMAL (MARGIN)")
                    elif st_cnt >= 2:
                        itm_st = (live_atm - cfg["step"]) if closed_side == "CALL" else (live_atm + cfg["step"])
                        if abs(sp_live - int(state.get("base_strike") or int(sel))) >= (500 if idx=="SENSEX" else 150) and str(itm_st) in s_map and itm_st != int(sel):
                            with lock: _manual_poc_save_current()  # old strike key first
                            state["selected_strike"] = itm_st
                            state["start_hm"] = datetime.now(IST).strftime("%H:%M")
                            with lock:
                                _manual_poc_restore(idx, itm_st, state.get("selected_exp",""))
                                _clear_stale_data(f"STRIKE SHIFT {sel} -> {itm_st}: enter manual POC for {itm_st}, old data cleared",
                                                  _data_ctx(idx,itm_st,state.get("selected_exp",""),pending=True))
                            state["strike_trade_count"] = 0
                            state["next_prod"] = "INTRA"
                            log_order(f"🛡️ 2/2 DONE ON {sel} -> AUTO SHIFT TO ITM {itm_st} (INTRA)")

        prev_hm = bars[-2]["t"] if len(bars) >= 2 else cur_hm
        _risk_blocked = bool(state.get("risk",{}).get("blocked")) or sig.get("trades",0) > 3
        _sl_ok = 0 < float(sig.get("sl",0) or 0) < float(sig.get("entry",0) or 0)
        if not pos and want_dir in (1, -1) and not _risk_blocked and _sl_ok and sig["time"] in (cur_hm, prev_hm) and state.get("last_order_hm") != sig["time"]:
            side_s = "CALL" if want_dir == 1 else "PUT"
            sec_s = str(pair["ce_id"] if want_dir == 1 else pair["pe_id"])
            with lock:
                state["last_order_hm"] = sig["time"]
                prod_use = state["next_prod"]
            if place_dhan_mkt("B", sec_s, lot_qty, cfg["exch_str"], prod_use, f"BUY {side_s} ({sel})"):
                with lock:
                    state["live_pos"] = {"side": side_s, "sec_id": sec_s, "qty": lot_qty, "prod": prod_use, "entry": ce_live if want_dir == 1 else pe_live}

def schedule_refresh(force=False):
    """Coalesce refresh requests: one running + at most one pending.
    Worker ticks (force=False) are dropped while a refresh runs;
    explicit START/cfg (force=True) queue exactly one follow-up."""
    with _refresh_guard:
        if _refresh_state["running"]:
            if force: _refresh_state["pending"] = True
            return False
        _refresh_state["running"] = True
    def _run():
        while True:
            try:
                refresh_bars_and_signals()
            except Exception as e:
                with lock:
                    state["last_update"] = f"Retry: {str(e)[:28]}"
            with _refresh_guard:
                if _refresh_state["pending"]:
                    _refresh_state["pending"] = False
                    continue
                _refresh_state["running"] = False
                return
    threading.Thread(target=_run, daemon=True).start()
    return True

def worker():
    while True:
        try:
            if dhan_client["api"]:
                schedule_refresh()
        except Exception:
            pass
        time.sleep(5.0)
@app.route("/api/connect", methods=["POST"])
@require_app_password
def api_connect():
    tok = (request.json or dict()).get("token", "").strip()
    if not tok:
        return jsonify({"ok": False})
    try:
        try:
            from dhanhq import DhanContext
            dhan_client["api"] = dhanhq(DhanContext(CLIENT_ID, tok))
        except ImportError:
            dhan_client["api"] = dhanhq(CLIENT_ID, tok)
        dhan_client["token"] = tok
        with lock:
            state["stopped"] = True
            state["auto_trade"] = False
            state["last_update"] = "Token Accepted · Loading Chain..."
        threading.Thread(target=load_chain_and_bars, args=(state["index"],), daemon=True).start()
        return jsonify({"ok": True})
    except Exception as e:
        with lock:
            state["last_update"] = f"Connect Err: {str(e)[:35]}"
        return jsonify({"ok": False})

@app.route("/api/cfg", methods=["POST"])
@require_app_password
def api_cfg():
    d = request.json or dict()
    with lock:
        if "auto_trade" in d:
            if state["stopped"] and bool(d["auto_trade"]):
                log_order("⚠️ CLICK ▶️ START FIRST TO UNLOCK FROM STOP STATE")
                return jsonify({"ok": False})
            if bool(d["auto_trade"]):
                if not _ctx_matches(state.get("data_context")):  # POC optional, no block
                    _msg="STRIKE DATA NOT READY: wait for header/data match, then GO LIVE"
                    log_order("⚠️ GO LIVE BLOCKED · "+_msg)
                    return jsonify({"ok": False, "error": _msg})
            state["auto_trade"] = bool(d["auto_trade"])
            if state["auto_trade"]:
                state["max_trades"] = _simple_cfg()["max_trades_live"]; state.setdefault("risk",{})["max_trades_day"]=state["max_trades"]
            state["start_hm"] = datetime.now(IST).strftime("%H:%M") if state["auto_trade"] else "09:15"
            log_order(f"MODE -> {'LIVE TRADE (REAL DHAN)' if state['auto_trade'] else 'PAPER TRADE (FULL DAY P&L)'}")
            return jsonify({"ok": True})
        if any(k in d for k in ("simple_target_pct","simple_target_pct_small","simple_sl_pct","simple_trail_mode","simple_trail_step_pct","simple_max_trades_history","simple_max_trades_live","simple_entry_until")):
            _sc=state.setdefault("simple_config",{"target_pct":10.0,"target_pct_small":5.0,"sl_pct":8.0,"trail_mode":"trend","trail_step_pct":5.0,"max_trades_history":0,"max_trades_live":3,"entry_until":"15:15"})
            for _dk,_k in (("simple_target_pct","target_pct"),("simple_target_pct_small","target_pct_small"),("simple_sl_pct","sl_pct"),("simple_trail_mode","trail_mode"),("simple_trail_step_pct","trail_step_pct"),("simple_max_trades_history","max_trades_history"),("simple_max_trades_live","max_trades_live"),("simple_entry_until","entry_until")):
                if _dk in d: _sc[_k]=d[_dk]
            state["simple_config"]=_simple_cfg(_sc)  # clamp/sanitise
            state["max_trades"]=state["simple_config"]["max_trades_live"]; state.setdefault("risk",{})["max_trades_day"]=state["max_trades"]
            log_order(f"SIMPLE -> Target {state['simple_config']['target_pct']:g}% · Range/2nd {state['simple_config']['target_pct_small']:g}% · SL {state['simple_config']['sl_pct']:g}% · Trail {state['simple_config']['trail_mode']} {state['simple_config']['trail_step_pct']:g}% steps · History max {state['simple_config']['max_trades_history'] or 'unlimited'} · Live max {state['simple_config']['max_trades_live'] or 'unlimited'} · Entry till {state['simple_config']['entry_until']}")
            if dhan_client["api"]:
                schedule_refresh(force=True)
            return jsonify({"ok": True, "simple_config": state["simple_config"]})
        if any(k in d for k in ("manual_ce_poc","manual_pe_poc","manual_poc_clear")):
            _mp=_manual_poc(state.get("manual_poc"))
            if d.get("manual_poc_clear"):
                _mp={"ce":0.0,"pe":0.0}
            else:
                if "manual_ce_poc" in d: _mp["ce"]=d["manual_ce_poc"]
                if "manual_pe_poc" in d: _mp["pe"]=d["manual_pe_poc"]
                _mp=_manual_poc(_mp)
            state["manual_poc"]=_mp
            if d.get("manual_poc_clear"):
                state.setdefault("manual_poc_store",{}).pop(_manual_poc_key(),None)
            else:
                _manual_poc_save_current()
            log_order(f"MANUAL POC -> CALL {_mp['ce']:g} · PUT {_mp['pe']:g} (0=auto)")
            if dhan_client["api"]:
                schedule_refresh(force=True)
            return jsonify({"ok": True, "manual_poc": _mp})
        if "show_dex" in d or "show_dom" in d or "show_smi" in d or "show_cpr" in d:
            cfg_ui=state.setdefault("ui_config",{"show_dex":False,"show_dom":False,"show_smi":False,"show_cpr":False})
            for _k in ("show_dex","show_dom","show_smi","show_cpr"):
                cfg_ui.setdefault(_k, False)
                if _k in d: cfg_ui[_k]=bool(d[_k])
            return jsonify({"ok": True, "ui_config": cfg_ui})
        if "cpr_prev_high" in d or "cpr_prev_low" in d or "cpr_prev_close" in d:
            cp=state.setdefault("cpr_prev",{"high":0.0,"low":0.0,"close":0.0})
            for _k,_dk in (("high","cpr_prev_high"),("low","cpr_prev_low"),("close","cpr_prev_close")):
                if _dk in d:
                    try: cp[_k]=max(0.0,float(d[_dk] or 0))
                    except Exception: cp[_k]=0.0
            return jsonify({"ok": True, "cpr_prev": cp})
        if "auto_strike" in d:
            state["auto_strike"] = bool(d["auto_strike"])
            log_order(f"AUTO STRIKE SHIFT -> {'ON' if state['auto_strike'] else 'OFF (MANUAL STRIKE LOCKED)'}")
        if "scalp_on" in d:
            state["scalp_on"] = bool(d["scalp_on"])
            log_order(f"EXIT MODE -> {'SCALP ' + str(state['scalp_pts']) + ' PT' if state['scalp_on'] else 'GAMMA / TREND HOLD'}")
        if "scalp_pts" in d:
            state["scalp_pts"] = max(1.0, float(d["scalp_pts"] or 10.0))
        if "orb_hr" in d:
            state["orb_hr"] = max(9, min(15, int(d["orb_hr"] or 9)))
        if "orb_min" in d:
            state["orb_min"] = max(0, min(59, int(d["orb_min"] if d["orb_min"] is not None else 15)))
        if "orb_period" in d:
            state["orb_period"] = max(1, min(120, int(d["orb_period"] or 5)))
        if "zone_res" in d:
            state["zone_res"] = max(0.0, float(d["zone_res"] or 0.0))
        if "zone_sup" in d:
            state["zone_sup"] = max(0.0, float(d["zone_sup"] or 0.0))
        if "opt_zone_res" in d:
            state["opt_zone_res"] = max(0.0, float(d["opt_zone_res"] or 0.0))
        if "opt_zone_sup" in d:
            state["opt_zone_sup"] = max(0.0, float(d["opt_zone_sup"] or 0.0))
        if "nifty_lots" in d:
            state["nifty_lots"] = max(1, int(d["nifty_lots"] or 1))
        if "sensex_lots" in d:
            state["sensex_lots"] = max(1, int(d["sensex_lots"] or 1))
        # index/exp/strike handled below with parity guard

    if any(k in d for k in ("index", "exp", "strike")):
        with lock:
            _new_index=str(d.get("index") or state["index"])
            if _new_index not in INDEX_CFG:
                return jsonify({"ok": False, "error": f"INDEX BLOCKED: {_new_index} not supported"})
            _index_changed=_new_index!=state["index"]
            # Index switch: dropdown exp/strike are stale old-index values; ignore them, load ATM.
            _new_exp="" if _index_changed else str(d.get("exp") or state.get("selected_exp",""))
            try: _new_strike=0 if _index_changed else int(d.get("strike",0) or state.get("selected_strike",0) or 0)
            except Exception: _new_strike=0
            if (not _index_changed and "strike" in d and _new_strike>0
                    and state.get("strikes") and _new_strike not in state["strikes"]):
                _msg=f"STRIKE BLOCKED: {_new_strike} not in {state['index']} {state.get('selected_exp','')} chain - header/data unchanged, no trades"
                state["data_warning"]=_msg; log_order("⚠️ "+_msg)
                return jsonify({"ok": False, "error": _msg})
            _changed=(_index_changed or _new_exp!=state.get("selected_exp","")
                      or (_new_strike>0 and _new_strike!=int(state.get("selected_strike",0) or 0)))
            _pending=bool((state.get("data_context") or {}).get("pending"))
            if _changed:
                _manual_poc_save_current()  # OLD index/strike/exp key first
                _now_hm=datetime.now(IST).strftime("%H:%M")
                state["start_hm"]=_now_hm if _now_hm>"09:20" else "09:15"
                state["index"]=_new_index; state["selected_exp"]=_new_exp
                if _index_changed:
                    state["selected_strike"]=0; state["strikes"]=list()
                    state["strike_map"]=dict(); state["expiries"]=list(); state["base_strike"]=0
                elif _new_strike>0:
                    state["selected_strike"]=_new_strike
                    state["base_strike"]=_new_strike; state["base_spot"]=state.get("spot",0.0)
                state["auto_strike"]=False; state["stopped"]=True; state["auto_trade"]=False
                _manual_poc_restore(_new_index,_new_strike,_new_exp)
                _clear_stale_data(f"LOADING {_new_index} {_new_strike or 'ATM'} {_new_exp} - old strike data cleared",
                                  _data_ctx(_new_index,_new_strike,_new_exp,pending=True))
                _load_args=(_new_index,_new_exp,_new_strike,True)
            elif _pending or not state.get("chart"):
                _load_args=(_new_index,_new_exp,_new_strike,True)
            else:
                _load_args=None  # same strike: refresh only, keep history/panels
        if _load_args:
            threading.Thread(target=load_chain_and_bars, args=_load_args, daemon=True).start()
        elif dhan_client["api"]:
            schedule_refresh(force=True)
    elif dhan_client["api"]:
        schedule_refresh(force=True)
    return jsonify({"ok": True})

@app.route("/api/reset", methods=["POST"])
@require_app_password
def api_reset():
    with lock:
        state["start_hm"] = "09:15" if not state["auto_trade"] else datetime.now(IST).strftime("%H:%M")
        state["trades_today"] = 0
        state["strike_trade_count"] = 0
        state["next_prod"] = "INTRA"
        # History preserved: refresh recomputes full-day replay ledger;
        # Reset only restarts live budget/session (paper: from 09:15).
        log_order("🔄 LIVE BUDGET & ROTATION RESET · FULL-DAY HISTORY PRESERVED (STOP STATE PRESERVED)")
    if dhan_client["api"]:
        schedule_refresh(force=True)
    return jsonify({"ok": True})

@app.route("/api/stop", methods=["POST"])
@require_app_password
def api_stop():
    with lock:
        state["auto_trade"] = False
        state["stopped"] = True
        pos = state["live_pos"]
        exch_str = INDEX_CFG[state["index"]]["exch_str"]
    if pos:
        place_dhan_mkt("S", pos["sec_id"], pos["qty"], exch_str, pos["prod"], f"🛑 EMERGENCY EXIT {pos['side']}")
        with lock:
            state["live_pos"] = None
    log_order("🛑 STOP ACTIVATED · TRADING LOCKED UNTIL ▶️ START IS CLICKED")
    return jsonify({"ok": True})

@app.route("/api/start", methods=["POST"])
@require_app_password
def api_start():
    _d = request.json or dict()
    with lock:
        if "manual_ce_poc" in _d or "manual_pe_poc" in _d:
            _cur=_manual_poc(state.get("manual_poc"))
            if "manual_ce_poc" in _d: _cur["ce"]=_d["manual_ce_poc"]
            if "manual_pe_poc" in _d: _cur["pe"]=_d["manual_pe_poc"]
            state["manual_poc"]=_manual_poc(_cur); _manual_poc_save_current()
        _mp=_manual_poc(state.get("manual_poc"))  # POC optional alert-only: START never blocked on POC zero/stale
        if not int(state.get("selected_strike",0) or 0) or not _ctx_matches(state.get("data_context")):
            _msg="STRIKE DATA NOT READY: wait until header strike data loads (no mismatch), then START"
            log_order("⚠️ START BLOCKED · "+_msg)
            return jsonify({"ok": False, "error": _msg, "manual_poc": _mp})
        state["stopped"] = False
        # Preserve session start (strike switch / auto GO LIVE time);
        # explicit Reset restores full-day paper replay from 09:15.
        if state["auto_trade"]:
            state["start_hm"] = datetime.now(IST).strftime("%H:%M")
        log_order(f"▶️ START CLICKED · RUNNING ON {state['index']} {state['selected_strike']}")
        # Instant feedback: banner flips now, not after full refresh.
        if int(state.get("sig",{}).get("dir",0) or 0) == 0:
            state["sig"]["status"] = f"▶️ RUNNING [{state['index']} {state['selected_strike']}] · refreshing..."
            state["sig"]["bg"] = "#065f46"
        state["last_update"] = datetime.now(IST).strftime("%H:%M:%S IST (RUNNING)")
    if dhan_client["api"]:
        schedule_refresh(force=True)
    return jsonify({"ok": True})

@app.route("/api/state")
def api_state():
    # strike_map is server-only; serialising it under lock every 1s
    # poll blocked START/cfg lock acquisition. Copy shallow, dump
    # outside lock, retry if a nested dict mutates mid-dump.
    for _try in range(3):
        with lock:
            _payload = dict(state); _payload["strike_map"] = {}
            _payload.pop("manual_poc_store", None)
        try:
            return jsonify(_payload)
        except (RuntimeError, ValueError):
            continue
    with lock:
        return jsonify(dict(state, strike_map={}))
HTML = """<!doctype html><html><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1,maximum-scale=1">
<title>⚡ OpenTime ZonalEdge Scalp</title>
<style>
  :root { --bg:#0b1120; --card:#111827; --bar:#1e293b; --txt:#f8fafc; --sub:#94a3b8; --bdr:#1f2937; }
  * { box-sizing:border-box; }
  body { margin:0; font-family:system-ui,-apple-system,sans-serif; background:var(--bg); color:var(--txt); padding-bottom:24px; transition:background 0.2s,color 0.2s; }
  .bar { display:flex; flex-wrap:wrap; gap:8px; align-items:center; padding:8px 10px; min-height:46px; background:var(--card); border-bottom:1px solid var(--bdr); }
  .bar > * { flex:0 0 auto; } .bar span, .bar label, .bar a { font-size:11px; line-height:30px; white-space:nowrap; }
  input,select,button { height:30px; padding:0 8px; border-radius:6px; border:1px solid #334155; background:var(--bar); color:var(--txt); font-weight:700; font-size:12px; line-height:28px; vertical-align:middle; }
  input[type="color"] { padding:2px; width:30px; height:30px; cursor:pointer; }
  input[type="checkbox"] { width:15px; height:15px; cursor:pointer; accent-color:#10b981; }
  input:disabled { opacity:0.35; cursor:not-allowed; }
  button { cursor:pointer; background:#2563eb; border:none; color:#fff; }
  .mode-strip { padding:7px 12px; min-height:32px; font-size:12px; font-weight:800; display:flex; gap:12px; justify-content:space-between; align-items:center; }
  #cvdAlert { display:none; position:sticky; top:0; z-index:900; padding:10px 12px; font-size:16px; font-weight:900; text-align:center; color:#fff; align-items:center; justify-content:center; gap:12px; }
  #cvdAlert.above { background:#065f46; animation:cvdBlinkGreen 1s step-start infinite; }
  #cvdAlert.below { background:#991b1b; animation:cvdBlinkRed 1s step-start infinite; }
  @keyframes cvdBlinkGreen { 0%,100% { background:#065f46; } 50% { background:#10b981; } }
  @keyframes cvdBlinkRed { 0%,100% { background:#991b1b; } 50% { background:#ef4444; } }
  #cvdAlert button { height:26px; padding:0 10px; background:rgba(0,0,0,0.35); border:1px solid rgba(255,255,255,0.6); border-radius:6px; color:#fff; font-size:12px; font-weight:800; cursor:pointer; flex:0 0 auto; }
  #retestAlert { display:none; position:sticky; top:0; z-index:899; padding:10px 12px; font-size:16px; font-weight:900; text-align:center; color:#fff; align-items:center; justify-content:center; gap:12px; }
  #retestAlert.green { background:#065f46; animation:cvdBlinkGreen 1s step-start infinite; }
  #retestAlert.red { background:#991b1b; animation:cvdBlinkRed 1s step-start infinite; }
  #retestAlert button { height:26px; padding:0 10px; background:rgba(0,0,0,0.35); border:1px solid rgba(255,255,255,0.6); border-radius:6px; color:#fff; font-size:12px; font-weight:800; cursor:pointer; flex:0 0 auto; }
  #modeLabel { flex:1; min-width:0; overflow:hidden; text-overflow:ellipsis; white-space:nowrap; } #upd { flex:0 0 auto; margin-left:auto; text-align:right; white-space:nowrap; }
  .banner { margin:8px 10px; padding:10px 14px; min-height:48px; border-radius:8px; font-size:15px; line-height:1.25; font-weight:800; color:#fff; display:flex; flex-wrap:nowrap; gap:14px; justify-content:space-between; align-items:center; }
  #banner > span:first-child { flex:1 1 auto; min-width:0; overflow:hidden; text-overflow:ellipsis; white-space:nowrap; }
  #spotTxt { flex:0 0 auto; margin-left:auto; text-align:right; white-space:nowrap; font-size:13px !important; }
  .grid { display:grid; grid-template-columns:repeat(2,minmax(0,1fr)); grid-auto-rows:1fr; align-items:stretch; gap:8px; padding:0 10px 8px; }
  @media(min-width:768px){ .grid { grid-template-columns:repeat(5,minmax(0,1fr)); } }
  .kpi { background:var(--card); border:1px solid var(--bdr); border-radius:8px; padding:8px 10px; min-height:54px; display:flex; flex-direction:column; justify-content:center; }
  .simple-grid { display:grid; grid-template-columns:repeat(auto-fit,minmax(118px,1fr)); grid-auto-rows:1fr; align-items:stretch; gap:6px; margin-top:6px; }
  .simple-card { padding:7px 9px; }
  .profile-grid { display:grid; grid-template-columns:repeat(auto-fit,minmax(240px,1fr)); align-items:stretch; gap:6px; margin-top:6px; }
  .profile-card { padding:8px 10px; justify-content:flex-start; }
  @media(min-width:980px){ .simple-grid { grid-template-columns:repeat(10,minmax(0,1fr)); } .market-card { grid-column:span 2; } .power-card { grid-column:span 2; } }
  .power-card { color:#fff; text-align:center; align-items:center; }
  .power-card > span { color:rgba(255,255,255,0.85) !important; }
  .power-card.red { background:#991b1b; border-color:#ef4444; animation:cvdBlinkRed 1s step-start infinite; }
  .power-card.green { background:#065f46; border-color:#10b981; animation:cvdBlinkGreen 1s step-start infinite; }
  .power-card.neutral { background:var(--card); color:var(--txt); animation:none; }
  .power-card.neutral > span { color:var(--sub) !important; }
  #smiStrong { font-size:24px; font-weight:900; text-align:center; margin:6px 0; padding:8px 10px; border-radius:8px; color:#94a3b8; }
  #smiStrong.strong-ce { background:#065f46; color:#fff; animation:cvdBlinkGreen 1s step-start infinite; }
  #smiStrong.strong-pe { background:#991b1b; color:#fff; animation:cvdBlinkRed 1s step-start infinite; }
  .kpi > span { font-size:10px; line-height:1.2; color:var(--sub); display:block; text-transform:uppercase; margin-bottom:3px; white-space:nowrap; overflow:hidden; text-overflow:ellipsis; } .kpi b { font-size:14px; line-height:1.25; white-space:nowrap; overflow:hidden; text-overflow:ellipsis; }
  .box { margin:0 10px 8px; background:var(--card); border:1px solid var(--bdr); border-radius:8px; padding:10px; position:relative; }
  .pill { display:inline-block; padding:4px 8px; border-radius:5px; font-size:11px; font-weight:700; margin:2px; color:#fff; }
  table { width:100%; border-collapse:collapse; font-size:11px; margin-top:4px; }
  th,td { padding:6px 8px; border-bottom:1px solid var(--bdr); text-align:left; vertical-align:middle; white-space:nowrap; }
  #phase1Box table th:nth-child(2), #phase1Box table td:nth-child(2), #phase1Box table th:nth-child(4), #phase1Box table td:nth-child(4), #phase1Box table th:nth-child(6), #phase1Box table td:nth-child(6) { text-align:right; }
  #phase1Box table th:nth-child(3), #phase1Box table td:nth-child(3), #phase1Box table th:nth-child(5), #phase1Box table td:nth-child(5) { text-align:center; }
  th { color:var(--sub); font-size:10px; }
  #tip { position:fixed; display:none; pointer-events:none; background:rgba(15,23,42,0.95); color:#f8fafc; border:1px solid #38bdf8; border-radius:7px; padding:7px 10px; font-size:11px; line-height:1.45; z-index:999; box-shadow:0 6px 18px rgba(0,0,0,0.45); }
  #authOverlay { position:fixed; inset:0; background:rgba(2,6,23,0.94); z-index:9999; display:flex; align-items:center; justify-content:center; padding:16px; }
  .authCard { background:#111827; border:1px solid #334155; border-radius:12px; padding:22px; max-width:360px; width:100%; text-align:center; }
  .authCard input { width:100%; height:auto; margin:8px 0; padding:10px; font-size:13px; }
  .authCard button { width:100%; height:auto; padding:10px; margin-top:6px; font-size:13px; background:#10b981; color:#06281e; }
</style></head><body>
<div id="authOverlay">
  <div class="authCard">
    <h3 style="margin:0 0 6px">⚡ OpenTime · ZonalEdge Access</h3>
    <p style="font-size:12px;color:#94a3b8;margin:0 0 12px">One-Time Sign Up / Login to sync <a href="https://zonaledge.com" target="_blank" style="color:#38bdf8">ZonalEdge.com</a> pre-9:15 AM zones & terminal</p>
    <input id="authUser" type="text" placeholder="Username or ZonalEdge Email">
    <input id="authPass" type="password" placeholder="Create / Enter Password">
    <button onclick="doAuth()">Sign Up / Enter Terminal</button>
  </div>
</div>
"""
HTML += '<div id="tip"></div>'
HTML += '<div id="cvdAlert"><span id="cvdAlertTxt"></span><button onclick="dismissCvdAlert()">✕ Dismiss</button></div>'
HTML += '<div id="retestAlert"><span id="retestAlertTxt"></span><button onclick="dismissRetestAlert()">✕ Dismiss</button></div>'
HTML += '<div id="modeStrip" class="mode-strip" style="background:#1e3a8a;color:#dbeafe">'
HTML += '<span id="modeLabel">PAPER TRADE MODE - SIMULATED P&L ONLY (NO REAL ORDERS)</span>'
HTML += '<span id="upd" style="font-size:10px"></span></div>'
HTML += '<div id="authWarn" style="display:none;background:#7c2d12;color:#ffedd5;padding:6px 12px;font-size:11px;font-weight:800"></div>'
HTML += '<div id="zoneStrip" class="mode-strip" style="display:none;background:#7c2d12;color:#ffedd5"></div>'
HTML += '<div class="bar"><b>OpenTime</b>'
HTML += '<input id="tok" type="password" placeholder="Dhan Token" style="width:105px">'
HTML += '<button onclick="conn()">Connect</button>'
HTML += '<select id="idx" onchange="upd()"><option>NIFTY</option><option>SENSEX</option></select>'
HTML += '<select id="exp" onchange="upd()"></select>'
HTML += '<select id="st" onchange="upd()"></select>'
HTML += '<label style="display:inline-flex;align-items:center;gap:4px;font-size:11px;cursor:pointer" title="Auto-select ATM strike when Futures moves">'
HTML += '<input id="autoStChk" type="checkbox" onchange="toggleAutoStrike()">Auto Strike</label>'
HTML += '<span id="rotBadge" style="background:#0f766e;color:#fff;padding:4px 7px;border-radius:5px;font-size:11px;font-weight:800">NEXT: INTRA (0/2)</span>'
HTML += '<select id="themeSel" onchange="setTheme(this.value)" title="Theme">'
HTML += '<option value="slate">Slate</option><option value="oled">OLED Black</option><option value="light">Light</option><option value="navy">Ocean Blue</option></select>'
HTML += '<input id="bgPick" type="color" value="#0b1120" title="Custom Background" onchange="setCustomBg(this.value)"></div>'
HTML += '<div class="bar">'
HTML += '<button id="scalpBtn" onclick="toggleScalp()" style="background:#7e22ce">GAMMA/TREND: ON</button>'
HTML += '<span>Tgt:</span><input id="sPts" type="number" value="10" min="1" step="1" style="width:40px" onchange="saveParams()">'
HTML += '<span>ORB Hr:</span><input id="orbHr" type="number" value="9" min="9" max="15" style="width:36px" onchange="saveParams()">'
HTML += '<span>Min:</span><input id="orbMin" type="number" value="15" min="0" max="59" style="width:38px" onchange="saveParams()">'
HTML += '<span>Rng(m):</span><input id="orbPer" type="number" value="5" min="1" max="120" style="width:38px" onchange="saveParams()">'
HTML += '<span>N-Lot:</span><input id="nLots" type="number" value="1" min="1" style="width:36px" onchange="saveParams()">'
HTML += '<span>S-Lot:</span><input id="sLots" type="number" value="1" min="1" style="width:36px" disabled onchange="saveParams()">'
HTML += '<button id="autoBtn" onclick="toggleAuto()" style="background:#334155">PAPER (GO LIVE)</button>'
HTML += '<button onclick="resetLive()" style="background:#475569">Reset</button>'
HTML += '<button id="stopStartBtn" onclick="toggleStopStart()" style="background:#16a34a">START</button>'
HTML += '<button onclick="beep(880,0.18)" style="background:#0f766e">Sound</button></div>'
HTML += '<div class="bar">'
HTML += '<a href="https://zonaledge.com" target="_blank" style="color:#38bdf8;font-size:11px;font-weight:800;text-decoration:none">ZonalEdge:</a>'
HTML += '<span>Idx Res:</span><input id="zRes" type="number" step="5" placeholder="25450" style="width:62px" onchange="saveParams()">'
HTML += '<span>Idx Sup:</span><input id="zSup" type="number" step="5" placeholder="25250" style="width:62px" onchange="saveParams()">'
HTML += '<span>Opt Res:</span><input id="optZRes" type="number" step="0.5" placeholder="46.35" style="width:58px" onchange="saveParams()">'
HTML += '<span>Opt Sup:</span><input id="optZSup" type="number" step="0.5" placeholder="25.35" style="width:58px" onchange="saveParams()">'
HTML += '<button id="chartTypeBtn" onclick="toggleChartType()" style="background:#3b82f6">LINE CHART</button>'
HTML += '<button id="tsToggleBtn" onclick="toggleTsChart()" style="background:#0284c7">TS CHART: ON</button>'
HTML += '<button onclick="zoomChart(1.3)" style="background:#334155">Z+</button>'
HTML += '<button onclick="zoomChart(0.75)" style="background:#334155">Z-</button>'
HTML += '<button onclick="scrollNow()" style="background:#0f766e">NOW</button>'
HTML += '<label style="display:inline-flex;align-items:center;gap:4px;font-size:11px;font-weight:800;cursor:pointer"><input id="showDexChk" type="checkbox" onchange="toggleProfiles()">DEX Profile</label>'
HTML += '<label style="display:inline-flex;align-items:center;gap:4px;font-size:11px;font-weight:800;cursor:pointer"><input id="showDomChk" type="checkbox" onchange="toggleProfiles()">DOM Profile</label>'
HTML += '<label style="display:inline-flex;align-items:center;gap:4px;font-size:11px;font-weight:800;cursor:pointer"><input id="showSmiChk" type="checkbox" onchange="toggleSmi()">SMI</label><label style="display:inline-flex;align-items:center;gap:4px;font-size:11px;font-weight:800;cursor:pointer"><input id="showCprChk" type="checkbox" onchange="toggleCpr()">CPR</label></div>'
HTML += '<div id="banner" class="banner" style="background:#991b1b"><span>STOPPED - CLICK START TO BEGIN</span><span id="spotTxt" style="font-size:12px">SPOT: 0.00</span></div>'
HTML += '<div class="grid">'
HTML += '<div class="kpi"><span id="pnlTitle">PAPER NET P&L (PTS / RS)</span><b id="pnlKpi" style="color:#10b981">0.0 pts (Rs 0)</b><div id="trailInPnl" style="font-size:11px;font-weight:800;color:#f59e0b;margin-top:2px">Swing SL: - | Trail SL: - | Next 10% SL: -</div></div>'
HTML += '<div class="kpi"><span>WIN / LOSS - OPEN P&L</span><b id="wlKpi">0W / 0L - Rs 0</b></div>'
HTML += '<div class="kpi"><span>AUTO SWING-LOW SL (PTS)</span><b id="slKpi" style="color:#f59e0b">NONE</b></div>'
HTML += '<div class="kpi"><span>CALL LTP (Open) / CE ORB MID</span><b id="ceKpi" style="color:#14b8a6">0.00 / 0.00</b></div>'
HTML += '<div class="kpi"><span>PUT LTP (Open) / PE ORB MID</span><b id="peKpi" style="color:#f43f5e">0.00 / 0.00</b></div></div>'
# Phase 2 simple view: header cards + strike table + power (approx, display only)
HTML += '<div style="font-size:11px;font-weight:800;margin:4px 2px">Price colour: <span style="color:#10b981">GREEN ▼ Open &gt; LTP</span> &nbsp;|&nbsp; <span style="color:#ef4444">RED ▲ LTP &gt; Open</span></div>'
HTML += '<div class="box" id="phase1Box"><b style="font-size:11px;color:var(--sub)">SIMPLE VIEW - POC / TLOC / TREND / POWER (APPROX):</b>'
HTML += '<div class="simple-grid">'
for _lbl, _id, _col in [("Call Last Close","callLast","#14b8a6"),("Put Last Close","putLast","#f43f5e"),
                        ("CALL POC","callPoc","#10b981"),("PUT POC","putPoc","#ef4444"),
                        ("STRADDLE TLOC","strTloc","#f59e0b")]:
    HTML += '<div class="kpi simple-card"><span>' + _lbl + '</span><b id="' + _id + '" style="color:' + _col + ';font-size:16px">0.00</b></div>'
HTML += '<div class="kpi simple-card"><span>MultiTrend</span><b id="mtLbl" style="font-size:15px">NEUTRAL</b></div>'
HTML += '<div class="kpi simple-card market-card"><span>Market Trend</span><b style="font-size:15px;white-space:nowrap"><span id="mktLbl" style="display:inline">NEUTRAL</span> <span id="mktConf" style="display:inline;font-size:11px;color:var(--sub)">50%</span></b>'
HTML += '<div style="font-size:11px;font-weight:800;white-space:nowrap">CE <span id="ceDots" style="display:inline">RRRRR</span> <span id="ceGR" style="display:inline">0G/5R</span> &nbsp; PE <span id="peDots" style="display:inline">RRRRR</span> <span id="peGR" style="display:inline">0G/5R</span></div></div>'
# Power box right after Market Trend: red blink = Put Buyers Strong, green blink = Call Buyers Strong
HTML += '<div class="kpi simple-card power-card neutral" id="powerCard"><span>Power</span><b id="powSent" style="font-size:15px;white-space:nowrap">Neutral</b>'
HTML += '<div style="font-size:11px;font-weight:800;white-space:nowrap">Call <span id="callPow" style="display:inline">0</span> &nbsp; Put <span id="putPow" style="display:inline">0</span></div></div></div>'
HTML += '<div class="kpi" id="cprBox" style="margin:4px 0;display:none"><span>CPR (Central Pivot Range) - printed on chart top</span><b id="cprMain" style="font-size:15px">CPR: WAIT</b><div id="cprRule" style="font-size:11px;font-weight:700;color:var(--sub)"></div>'
HTML += '<div style="font-size:11px;font-weight:800;margin-top:4px">Prev Day H <input id="cprH" type="number" step="0.05" style="width:82px"> L <input id="cprL" type="number" step="0.05" style="width:82px"> C <input id="cprC" type="number" step="0.05" style="width:82px"> <button onclick="saveCpr()" style="background:#334155">Set CPR</button> <span style="color:var(--sub)">(blank = auto)</span></div></div>'
HTML += '<div class="box" style="overflow-x:auto" id="scrollWrap"><canvas id="cv" height="270"></canvas>'
HTML += '<div id="tsPaneWrap" style="border-top:1px dashed #334155;margin-top:4px;padding-top:4px">'
HTML += '<div style="font-size:10px;font-weight:800;color:#38bdf8;padding-left:10px">TS TRENDSCALPER CE (BLUE) / PE (RED) -100 TO +100 - DOT = ZERO CROSS UP - BUY = ALIGNED PRICE CROSS / OPENING DOMINANCE / TS DOT + TS>0</div>'
HTML += '<canvas id="tsCv" height="145"></canvas></div>'
HTML += '<div id="strGammaWrap" style="border-top:1px dashed #334155;margin-top:4px;padding-top:4px">'
HTML += '<div style="font-size:10px;font-weight:800;color:#f59e0b;padding-left:10px">STR CE (GREEN) / PE (RED) - SCALE +60 TO -120 - ZERO CROSS = TRIANGLE (STR optional, not a gate)</div>'
HTML += '<canvas id="strGammaCv" height="130"></canvas></div>'
HTML += '<div id="smiPaneWrap" style="border-top:1px dashed #334155;margin-top:4px;padding-top:4px;display:none">'
HTML += '<div style="font-size:10px;font-weight:800;color:#f59e0b;padding-left:10px">SMI BARS - <span style="color:#10b981">GREEN = CALL</span> / <span style="color:#ef4444">RED = PUT</span> - &#9670; = VOLUME SPIKE (x = multiple) &nbsp;<span id="smiLbl" style="color:var(--sub)"></span></div>'
HTML += '<canvas id="smiCv" height="110"></canvas></div></div>'
HTML += '<div id="simpleRule" style="font-size:13px;font-weight:900;text-align:center;margin-top:6px;padding:7px;border-radius:6px;background:var(--bar)">SIMPLE RULE: WAIT</div>'
HTML += '<div style="display:flex;flex-wrap:wrap;gap:8px;align-items:center;justify-content:center;margin-top:6px;font-size:11px;font-weight:800"><span>TS&gt;0 priority · dot continue optional</span><span>Target % (0=trail ON/manual)</span><input id="simpleTgtPct" type="number" value="10" min="0" max="50" step="0.1" style="width:52px" onchange="saveSimpleCfg()"><span>Range/2nd % (Fixed only)</span><input id="simpleTgtSmallPct" type="number" value="5" min="0" max="50" step="0.1" style="width:52px" onchange="saveSimpleCfg()"><span>Trail</span><select id="simpleTrailMode" onchange="saveSimpleCfg()"><option value="trend" selected>Trend</option><option value="fixed">Fixed</option></select><span>Step %</span><input id="simpleTrailStepPct" type="number" value="5" min="1" max="20" step="0.5" style="width:46px" onchange="saveSimpleCfg()"><span>SL %</span><input id="simpleSlPct" type="number" value="8" min="0.5" max="30" step="0.5" style="width:52px" onchange="saveSimpleCfg()"><span>Max History (0=∞)</span><input id="simpleMaxHist" type="number" value="0" min="0" max="100" step="1" style="width:52px" onchange="saveSimpleCfg()"><span>Max Live (0=∞)</span><input id="simpleMaxLive" type="number" value="3" min="0" max="100" step="1" style="width:52px" onchange="saveSimpleCfg()"><span>Entry Till</span><input id="simpleEntryUntil" type="time" value="15:15" min="09:15" max="15:29" style="width:86px" onchange="saveSimpleCfg()"></div>'
HTML += '<div style="display:flex;flex-wrap:wrap;gap:8px;align-items:center;justify-content:center;margin-top:6px;font-size:11px;font-weight:800"><span>Manual POC optional alert only (OptionStar):</span><span>CALL</span><input id="manualCePoc" type="number" min="0" step="0.05" placeholder="optional" style="width:76px" onchange="saveManualPoc()"><span>PUT</span><input id="manualPePoc" type="number" min="0" step="0.05" placeholder="optional" style="width:76px" onchange="saveManualPoc()"><button onclick="saveManualPoc()" style="background:#334155">Set POC</button><button onclick="clearManualPoc()" style="background:#7f1d1d">Clear POC</button><span id="manualPocStatus" style="color:var(--sub)">AUTO POC</span></div>'
HTML += '<div id="dataWarn" style="display:none;background:#7c2d12;color:#ffedd5;padding:6px 12px;font-size:11px;font-weight:800;margin-top:4px"></div>'
HTML += '<div id="dirBig" style="font-size:26px;font-weight:900;text-align:center;margin-top:6px">WAIT</div>'
HTML += '<div id="smiStrong" style="display:none">SMI: WAIT</div>'
HTML += '<div id="riskLine" style="font-size:11px;font-weight:800;text-align:center;color:var(--sub)"></div>'
HTML += '<div style="font-size:11px;font-weight:800;margin-top:6px">STR-zero <span id="strZero">0.00</span> &nbsp;|&nbsp; STR <span id="strVal">0.00</span> (<span id="strTrend">FLAT</span>, <span id="strRaise">NONE</span>)</div>'
HTML += '<div style="font-size:11px;font-weight:800;margin-top:8px">Power History</div>'
HTML += '<table style="margin-top:4px"><thead><tr><th>Time</th><th>Call Power</th><th>Put Power</th><th>Sentiment</th></tr></thead><tbody id="powHistBody"></tbody></table>'
HTML += '<div style="font-size:11px;font-weight:800;margin-top:4px">CVD CE <span id="cvdCe">0</span> <span id="cvdCeCh" style="color:var(--sub);font-weight:600"></span> &nbsp;|&nbsp; CVD PE <span id="cvdPe">0</span> <span id="cvdPeCh" style="color:var(--sub);font-weight:600"></span></div>'
HTML += '<div id="cvdSignal" style="font-size:22px;font-weight:900;text-align:center;margin:6px 0;color:#94a3b8">CVD: WAIT</div>'
HTML += '<table style="margin-top:6px"><thead><tr><th>Strike</th><th>CE LTP / Sellers SL</th><th>CE Trend</th><th>PE LTP / Sellers SL</th><th>PE Trend</th><th>Meter</th></tr></thead><tbody id="strikeBody"></tbody></table>'
HTML += '<div class="profile-grid" id="profileGrid" style="display:none">'
HTML += '<div class="kpi profile-card" id="dexCardCe"><span>DEX Profile CE (approx, volume profile)</span><div id="dexCe" style="font-size:11px"></div></div>'
HTML += '<div class="kpi profile-card" id="dexCardPe"><span>DEX Profile PE (approx, volume profile)</span><div id="dexPe" style="font-size:11px"></div></div>'
HTML += '<div class="kpi profile-card" id="domCard"><span id="domLbl" style="text-transform:none">DOM (approx, 15m candle volume split)</span><div id="domBox" style="font-size:11px"></div></div></div>'
HTML += '<div id="pocHist" style="font-size:10px;color:var(--sub);margin-top:4px"></div>'
HTML += '<div id="mktVotes" style="font-size:10px;color:var(--sub);margin-top:4px"></div></div>'
HTML += '<div class="box"><b style="font-size:11px;color:var(--sub)" id="ledgerTitle">PAPER TRADES & P&L LEDGER:</b>'
HTML += '<table><thead><tr><th>Entry</th><th>Exit</th><th>Side</th><th>Entry Rs</th><th>Exit Rs</th><th>Target Rs</th><th>SL Rs</th><th>Pts</th><th>P&L (Rs)</th><th>Exit Reason</th></tr></thead><tbody id="pnlBody"></tbody></table></div>'
HTML += '<div class="box"><div id="pills"></div><div id="logs" style="font-size:11px;color:var(--sub);margin-top:6px;max-height:85px;overflow-y:auto"></div></div>'
HTML += """<script>
let lastStatus = "", autoOn = false, scalpOn = false, isStopped = true, latestData = null, hoverIdx = -1;
let cvdAlertId = "", cvdDismissedId = localStorage.getItem('ot_cvd_dismissed') || "";
function dismissCvdAlert(){
  cvdDismissedId = cvdAlertId;
  try{ localStorage.setItem('ot_cvd_dismissed', cvdDismissedId); }catch(e){}
  document.getElementById('cvdAlert').style.display = 'none';
}
let retestAlertId = "", retestDismissedId = localStorage.getItem('ot_retest_dismissed') || "";
function dismissRetestAlert(){
  retestDismissedId = retestAlertId;
  try{ localStorage.setItem('ot_retest_dismissed', retestDismissedId); }catch(e){}
  document.getElementById('retestAlert').style.display = 'none';
}
let chartMode = "line", showTs = true, pxPerBar = 10, autoFollow = true, pulsePhase = 0;

function doAuth(){
  const u = document.getElementById('authUser').value.trim();
  const p = document.getElementById('authPass').value.trim();
  if(!u || !p){ alert('Enter username/email and password for one-time setup'); return; }
  localStorage.setItem('ot_ze_auth', JSON.stringify({u:u, ts:Date.now()}));
  document.getElementById('authOverlay').style.display = 'none';
}
(function(){
  if(localStorage.getItem('ot_ze_auth')) document.getElementById('authOverlay').style.display = 'none';
})();

const THEMES = {
  slate: { bg:'#0b1120', card:'#111827', bar:'#1e293b', txt:'#f8fafc', sub:'#94a3b8', bdr:'#1f2937' },
  oled:  { bg:'#000000', card:'#09090b', bar:'#18181b', txt:'#fafafa', sub:'#a1a1aa', bdr:'#27272a' },
  light: { bg:'#f1f5f9', card:'#ffffff', bar:'#e2e8f0', txt:'#0f172a', sub:'#475569', bdr:'#cbd5e1' },
  navy:  { bg:'#06142e', card:'#0b1f44', bar:'#132d5e', txt:'#f0f9ff', sub:'#93c5fd', bdr:'#1e3a8a' }
};

function setTheme(name){
  const t = THEMES[name] || THEMES.slate;
  Object.entries(t).forEach(([k,v]) => document.documentElement.style.setProperty('--'+k, v));
  document.getElementById('bgPick').value = t.bg;
  localStorage.setItem('ot_theme', name);
}

function setCustomBg(hex){
  document.documentElement.style.setProperty('--bg', hex);
  localStorage.setItem('ot_custom_bg', hex);
}

(function(){
  const saved = localStorage.getItem('ot_theme');
  if(saved && THEMES[saved]){ document.getElementById('themeSel').value = saved; setTheme(saved); }
  const cbg = localStorage.getItem('ot_custom_bg');
  if(cbg){ setCustomBg(cbg); }
})();

function toggleChartType(){
  chartMode = (chartMode === "line") ? "candle" : "line";
  document.getElementById('chartTypeBtn').innerText = (chartMode === "line") ? "LINE CHART" : "CANDLE CHART";
  if(latestData) draw(latestData);
}

async function toggleProfiles(){
  const showDex=document.getElementById('showDexChk').checked;
  const showDom=document.getElementById('showDomChk').checked;
  applyProfiles(showDex,showDom);
  localStorage.setItem('ot_show_dex',showDex?'1':'0');
  localStorage.setItem('ot_show_dom',showDom?'1':'0');
  try{ await fetch('/api/cfg',{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify({show_dex:showDex,show_dom:showDom})}); }catch(e){}
}
function applyProfiles(showDex,showDom){
  const dc=document.getElementById('dexCardCe'), dp=document.getElementById('dexCardPe'), dm=document.getElementById('domCard'), grid=document.getElementById('profileGrid');
  if(dc) dc.style.display=showDex?'':'none';
  if(dp) dp.style.display=showDex?'':'none';
  if(dm) dm.style.display=showDom?'':'none';
  if(grid) grid.style.display=(showDex||showDom)?'':'none';
  const cx=document.getElementById('showDexChk'), cm=document.getElementById('showDomChk');
  if(cx) cx.checked=!!showDex;
  if(cm) cm.checked=!!showDom;
}
(function(){ const dx=localStorage.getItem('ot_show_dex'), dm=localStorage.getItem('ot_show_dom');
  applyProfiles(dx==='1',dm==='1');
  if(dx!==null||dm!==null){ try{ fetch('/api/cfg',{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify({show_dex:dx==='1',show_dom:dm==='1'})}); }catch(e){} } })();
async function toggleSmi(){
  const show=document.getElementById('showSmiChk').checked;
  applySmi(show);
  localStorage.setItem('ot_show_smi',show?'1':'0');
  try{ await fetch('/api/cfg',{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify({show_smi:show})}); }catch(e){}
}
function applySmi(show){
  const pane=document.getElementById('smiPaneWrap'), lbl=document.getElementById('smiStrong'), chk=document.getElementById('showSmiChk');
  if(pane) pane.style.display=show?'':'none';
  if(lbl) lbl.style.display=show?'':'none';
  if(chk) chk.checked=!!show;
}
(function(){ const sm=localStorage.getItem('ot_show_smi'); applySmi(sm==='1');
  if(sm!==null){ try{ fetch('/api/cfg',{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify({show_smi:sm==='1'})}); }catch(e){} } })();
async function toggleCpr(){
  const show=document.getElementById('showCprChk').checked;
  applyCpr(show);
  localStorage.setItem('ot_show_cpr',show?'1':'0');
  try{ await fetch('/api/cfg',{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify({show_cpr:show})}); }catch(e){}
  if(latestData) draw(latestData);
}
function applyCpr(show){
  const box=document.getElementById('cprBox'), chk=document.getElementById('showCprChk');
  if(box) box.style.display=show?'':'none';
  if(chk) chk.checked=!!show;
}
(function(){ const cp=localStorage.getItem('ot_show_cpr'); applyCpr(cp==='1');
  if(cp!==null){ try{ fetch('/api/cfg',{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify({show_cpr:cp==='1'})}); }catch(e){} } })();
async function saveCpr(){
  const h=Number(document.getElementById('cprH').value||0), l=Number(document.getElementById('cprL').value||0), c=Number(document.getElementById('cprC').value||0);
  try{ await fetch('/api/cfg',{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify({cpr_prev_high:h,cpr_prev_low:l,cpr_prev_close:c})}); }catch(e){}
}
async function saveSimpleCfg(){
  const _tv=document.getElementById('simpleTgtPct').value, _sv=document.getElementById('simpleTgtSmallPct').value, t=(_tv===''||_tv==null?10:Number(_tv)), s=(_sv===''||_sv==null?5:Number(_sv)), sl=Number(document.getElementById('simpleSlPct').value||8), tm=document.getElementById('simpleTrailMode').value||'trend', tsp=Number(document.getElementById('simpleTrailStepPct').value||5), mh=Number(document.getElementById('simpleMaxHist').value||0), ml=Number(document.getElementById('simpleMaxLive').value||0), eu=document.getElementById('simpleEntryUntil').value||'15:15';
  try{ localStorage.setItem('ot_simple_cfg',JSON.stringify({t:t,s:s,sl:sl,tm:tm,tsp:tsp,mh:mh,ml:ml,eu:eu})); }catch(e){}
  try{ await fetch('/api/cfg',{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify({simple_target_pct:t,simple_target_pct_small:s,simple_sl_pct:sl,simple_trail_mode:tm,simple_trail_step_pct:tsp,simple_max_trades_history:mh,simple_max_trades_live:ml,simple_entry_until:eu})}); }catch(e){}
}
(function(){ try{ const v=JSON.parse(localStorage.getItem('ot_simple_cfg')||'null');
  if(v){ document.getElementById('simpleTgtPct').value=v.t??10; document.getElementById('simpleTgtSmallPct').value=v.s??5; document.getElementById('simpleSlPct').value=v.sl??8; document.getElementById('simpleTrailMode').value=v.tm??'trend'; document.getElementById('simpleTrailStepPct').value=v.tsp??5; document.getElementById('simpleMaxHist').value=v.mh??0; document.getElementById('simpleMaxLive').value=v.ml??3; document.getElementById('simpleEntryUntil').value=v.eu??'15:15';
    fetch('/api/cfg',{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify({simple_target_pct:v.t??10,simple_target_pct_small:v.s??5,simple_sl_pct:v.sl??8,simple_trail_mode:v.tm??'trend',simple_trail_step_pct:v.tsp??5,simple_max_trades_history:v.mh??0,simple_max_trades_live:v.ml??3,simple_entry_until:v.eu??'15:15'})}); }
}catch(e){} })();

let _pendingManualPoc=null; let _manualPocPostedKey=''; let _manualPocEditTs=0;
function _mpKey(d){ return _istDate()+'|'+((d||latestData||{}).index||'')+'|'+((d||latestData||{}).selected_strike||0)+'|'+((d||latestData||{}).selected_exp||''); }
function _mpMap(){ try{ return JSON.parse(localStorage.getItem('ot_manual_poc_map')||'{}'); }catch(e){ return {}; } }
function _mpSaveMap(ce,pe){ try{ const m=_mpMap(); const k=_mpKey(); if(ce>0||pe>0) m[k]={ce:ce,pe:pe}; else delete m[k];
  Object.keys(m).forEach(x=>{ if(!x.startsWith(_istDate()+'|')) delete m[x]; });
  localStorage.setItem('ot_manual_poc_map',JSON.stringify(m)); }catch(e){} }
function _istDate(){ try{ return new Date().toLocaleDateString('en-CA',{timeZone:'Asia/Kolkata'}); }catch(e){ return ''; } }
async function _postManualPoc(ce,pe,clear){
  try{ await fetch('/api/cfg',{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify(clear?{manual_poc_clear:true}:{manual_ce_poc:ce,manual_pe_poc:pe})}); }catch(e){}
}
async function saveManualPoc(){
  const ce=Number(document.getElementById('manualCePoc').value||0), pe=Number(document.getElementById('manualPePoc').value||0);
  _pendingManualPoc=null; _manualPocEditTs=Date.now(); _manualPocPostedKey=_mpKey()+'|'+ce+'|'+pe;
  _mpSaveMap(ce,pe);
  try{ if(ce>0||pe>0) localStorage.setItem('ot_manual_poc',JSON.stringify({ce:ce,pe:pe,date:_istDate(),index:(latestData||{}).index||'',strike:(latestData||{}).selected_strike||0,exp:(latestData||{}).selected_exp||''}));
       else localStorage.removeItem('ot_manual_poc'); }catch(e){}
  await _postManualPoc(ce,pe,false);
}
async function clearManualPoc(){
  _pendingManualPoc=null;
  document.getElementById('manualCePoc').value=''; document.getElementById('manualPePoc').value='';
  _manualPocEditTs=Date.now(); _manualPocPostedKey=''; _mpSaveMap(0,0);
  try{ localStorage.removeItem('ot_manual_poc'); }catch(e){}
  await _postManualPoc(0,0,true);
}
(function(){ try{ const v=JSON.parse(localStorage.getItem('ot_manual_poc')||'null');
  if(v && v.date===_istDate() && (v.ce>0||v.pe>0)){ _pendingManualPoc=v;
    const m=_mpMap(); m[_istDate()+'|'+(v.index||'')+'|'+(v.strike||0)+'|'+(v.exp||'')]={ce:v.ce||0,pe:v.pe||0};
    localStorage.setItem('ot_manual_poc_map',JSON.stringify(m)); }
}catch(e){} })();
function toggleTsChart(){
  showTs = !showTs;
  document.getElementById('tsPaneWrap').style.display = showTs ? 'block' : 'none';
  const btn = document.getElementById('tsToggleBtn');
  btn.innerText = showTs ? 'TS CHART: ON' : 'TS CHART: OFF';
  btn.style.background = showTs ? '#0284c7' : '#334155';
  if(latestData && showTs) drawTs(latestData);
}

function zoomChart(mult){
  pxPerBar = Math.min(36, Math.max(4, Math.round(pxPerBar * mult)));
  if(latestData) draw(latestData);
}

function scrollNow(){
  autoFollow = true;
  const wrap = document.getElementById('scrollWrap');
  wrap.scrollLeft = wrap.scrollWidth;
}

function beep(freq, dur){
  try {
    const ctx = new (window.AudioContext || window.webkitAudioContext)();
    const o = ctx.createOscillator(), g = ctx.createGain();
    o.frequency.value = freq; o.connect(g); g.connect(ctx.destination);
    o.start(); g.gain.exponentialRampToValueAtTime(0.0001, ctx.currentTime + dur); o.stop(ctx.currentTime + dur);
  } catch(e){}
}
"""
HTML += """
const _origFetch = window.fetch.bind(window);
window.fetch = async (url, opts={}) => {
  if(opts && opts.method === 'POST'){
    opts.headers = Object.assign({}, opts.headers||{}, {'X-App-Password': sessionStorage.getItem('app_pw')||''});
  }
  let r = await _origFetch(url, opts);
  if(r.status === 401){
    const pw = prompt('Enter app password');
    if(pw){ sessionStorage.setItem('app_pw', pw);
      opts.headers = Object.assign({}, opts.headers||{}, {'X-App-Password': pw});
      r = await _origFetch(url, opts);
    }
  }
  return r;
};
async function conn(){
  const t = document.getElementById('tok').value.trim();
  if(!t){ alert('Please paste your Dhan Daily Token first'); return; }
  document.getElementById('upd').innerText = 'Connecting...';
  await fetch('/api/connect',{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify({token:t})});
}

async function upd(){
  const _idx=document.getElementById('idx').value;
  const _switched=latestData && latestData.index && _idx!==latestData.index;
  const r=await fetch('/api/cfg',{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify({
    index:_idx,
    exp:_switched?'':document.getElementById('exp').value,
    strike:_switched?0:Number(document.getElementById('st').value||0)
  })});
  try{ const j=await r.json(); if(j&&j.ok===false&&j.error) alert(j.error); }catch(e){}
}

async function toggleAutoStrike(){
  const chk = document.getElementById('autoStChk').checked;
  await fetch('/api/cfg',{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify({auto_strike:chk})});
}

async function toggleAuto(){
  if(isStopped){ alert('Trading is currently STOPPED. Click START first to begin.'); return; }
  if(!autoOn && !confirm('Switch to LIVE TRADE MODE? Real market orders will be placed in your Dhan account!')) return;
  autoOn = !autoOn;
  await fetch('/api/cfg',{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify({auto_trade:autoOn})});
}

async function toggleScalp(){
  scalpOn = !scalpOn;
  await fetch('/api/cfg',{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify({scalp_on:scalpOn})});
}

async function saveParams(){
  await fetch('/api/cfg',{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify({
    orb_hr:Number(document.getElementById('orbHr').value||9),
    orb_min:Number(document.getElementById('orbMin').value||15),
    orb_period:Number(document.getElementById('orbPer').value||5),
    scalp_pts:Number(document.getElementById('sPts').value||10),
    zone_res:Number(document.getElementById('zRes').value||0),
    zone_sup:Number(document.getElementById('zSup').value||0),
    opt_zone_res:Number(document.getElementById('optZRes').value||0),
    opt_zone_sup:Number(document.getElementById('optZSup').value||0),
    nifty_lots:Number(document.getElementById('nLots').value||1),
    sensex_lots:Number(document.getElementById('sLots').value||1)
  })});
}

async function resetLive(){ await fetch('/api/reset',{method:'POST'}); }

async function toggleStopStart(){
  if(!isStopped){
    if(!confirm('STOP ALL and square off any open live position immediately?')) return;
    beep(330, 0.35);
    await fetch('/api/stop',{method:'POST'});
  } else {
    const ce=Number(document.getElementById('manualCePoc').value||0), pe=Number(document.getElementById('manualPePoc').value||0);
    if(ce>0||pe>0) _mpSaveMap(ce,pe);  // POC rides with START: one request, no extra cfg/refresh
    beep(880, 0.2);
    document.getElementById('upd').innerText = 'Starting...';
    const r=await fetch('/api/start',{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify({manual_ce_poc:ce,manual_pe_poc:pe})});
    poll();
    try{ const j=await r.json(); if(j&&j.ok===false&&j.error) alert(j.error); }catch(e){}
  }
}
"""
HTML += """
function draw(d){
  latestData = d;
  const cv = document.getElementById('cv'), wrap = document.getElementById('scrollWrap');
  if(!d.chart || d.chart.length < 2) return;
  const w = Math.max(wrap.clientWidth - 16, d.chart.length * pxPerBar), h = 270, dpr = window.devicePixelRatio || 1;
  cv.style.width = w + 'px'; cv.width = w * dpr; cv.height = h * dpr;
  const ctx = cv.getContext('2d'); ctx.setTransform(dpr,0,0,dpr,0,0);
  const vals = d.chart.flatMap(p => new Array(p.ch || p.ce, p.cl || p.ce, p.ph || p.pe, p.pl || p.pe));
  if(d.sig.ce_mid > 0) vals.push(d.sig.ce_mid);
  if(d.sig.pe_mid > 0) vals.push(d.sig.pe_mid);
  if(d.sig.dir !== 0 && d.sig.sl > 0) vals.push(d.sig.sl);
  if(d.opt_zone_res > 0) vals.push(d.opt_zone_res);
  if(d.opt_zone_sup > 0) vals.push(d.opt_zone_sup);
  const minV = Math.min(...vals)*0.94, maxV = Math.max(...vals)*1.06;
  const toX = i => 12 + (i/(d.chart.length-1))*(w-78);
  const toY = v => 64 + (1 - (v-minV)/Math.max(maxV-minV,1))*(h-86);

  if(d.opt_zone_res > 0){
    const yR = toY(d.opt_zone_res);
    ctx.fillStyle = 'rgba(239, 68, 68, 0.14)';
    ctx.fillRect(12, yR - 7, w - 78, 14);
    ctx.setLineDash(new Array(6, 3)); ctx.strokeStyle = '#ef4444';
    ctx.beginPath(); ctx.moveTo(12, yR); ctx.lineTo(w - 66, yR); ctx.stroke(); ctx.setLineDash(new Array());
    ctx.fillStyle = '#ef4444'; ctx.font = 'bold 9px sans-serif';
    ctx.fillText('RES ' + d.opt_zone_res, w - 64, yR + 3);
  }
  if(d.opt_zone_sup > 0){
    const yS = toY(d.opt_zone_sup);
    ctx.fillStyle = 'rgba(16, 185, 129, 0.14)';
    ctx.fillRect(12, yS - 7, w - 78, 14);
    ctx.setLineDash(new Array(6, 3)); ctx.strokeStyle = '#10b981';
    ctx.beginPath(); ctx.moveTo(12, yS); ctx.lineTo(w - 66, yS); ctx.stroke(); ctx.setLineDash(new Array());
    ctx.fillStyle = '#10b981'; ctx.font = 'bold 9px sans-serif';
    ctx.fillText('SUP ' + d.opt_zone_sup, w - 64, yS + 3);
  }
  if(d.zone_res > 0 || d.zone_sup > 0){
    ctx.fillStyle = 'rgba(56, 189, 248, 0.95)'; ctx.font = 'bold 10px sans-serif';
    ctx.fillText('ZonalEdge ' + d.index + ' Zones -> Res: ' + (d.zone_res || '--') + ' | Sup: ' + (d.zone_sup || '--'), 14, 13);
  }
"""
HTML += """
  // CPR printed on chart top strip (index scale, separate from premium lines below)
  const cpr = ((d.phase1 || {}).cpr) || {};
  if(d.ui_config && d.ui_config.show_cpr === true){
  ctx.fillStyle = 'rgba(245,158,11,0.08)'; ctx.fillRect(12, 2, w - 78, 56);
  ctx.font = 'bold 10px sans-serif';
  if(cpr.pivot > 0){
    const cMin = Math.min(cpr.bottom, d.spot || cpr.bottom), cMax = Math.max(cpr.top, d.spot || cpr.top);
    const cPad = Math.max((cMax - cMin) * 0.35, cpr.pivot * 0.0006);
    const cY = v => 6 + (1 - (v - (cMin - cPad)) / Math.max((cMax + cPad) - (cMin - cPad), 1)) * 46;
    ctx.fillStyle = 'rgba(245,158,11,0.20)';
    ctx.fillRect(12, cY(cpr.top), w - 78, Math.max(2, cY(cpr.bottom) - cY(cpr.top)));
    const cLine = (v, col, lbl, dash) => { const y = cY(v); ctx.setLineDash(dash); ctx.strokeStyle = col; ctx.lineWidth = 1.6;
      ctx.beginPath(); ctx.moveTo(12, y); ctx.lineTo(w - 66, y); ctx.stroke(); ctx.setLineDash(new Array());
      ctx.fillStyle = col; ctx.fillText(lbl + ' ' + v.toFixed(2), 14, Math.max(11, y - 2)); };
    cLine(cpr.tc, '#10b981', 'CPR TC', new Array());
    cLine(cpr.pivot, '#f59e0b', 'PIVOT', new Array(5, 3));
    cLine(cpr.bc, '#ef4444', 'CPR BC', new Array());
    if(d.spot > 0){ const sy = cY(d.spot); ctx.fillStyle = '#ffffff';
      ctx.beginPath(); ctx.arc(w - 78, sy, 4, 0, Math.PI*2); ctx.fill();
      ctx.fillText('SPOT ' + d.spot.toFixed(2), w - 170, Math.max(11, sy - 5)); }
    ctx.fillStyle = '#f59e0b';
    ctx.fillText('CPR ' + (cpr.width_class || '') + ' | ' + (cpr.mode || 'WAIT') + ' | Price ' + (cpr.position || ''), 190, 11);
  } else {
    ctx.fillStyle = '#f59e0b';
    ctx.fillText('CPR: enter Prev Day H/L/C in CPR box (or wait auto data)', 14, 20);
  }
  }
  ctx.fillStyle = '#94a3b8'; ctx.font = 'bold 10px sans-serif';
  const stepLbl = Math.max(5, Math.round(140 / pxPerBar));
  for(let i=0;i<d.chart.length;i+=stepLbl) ctx.fillText(d.chart[i].t, toX(i)-12, h-6);

  if(chartMode === "candle"){
    const cw = Math.max(3, Math.min(10, pxPerBar * 0.55));
    d.chart.forEach((p, i) => {
      const x = toX(i);
      ctx.strokeStyle = '#10b981'; ctx.fillStyle = p.ce >= p.co ? '#10b981' : '#065f46';
      ctx.beginPath(); ctx.moveTo(x - cw*0.3, toY(p.ch)); ctx.lineTo(x - cw*0.3, toY(p.cl)); ctx.stroke();
      const cy1 = toY(Math.max(p.co, p.ce)), cy2 = toY(Math.min(p.co, p.ce));
      ctx.fillRect(x - cw*0.7, cy1, cw*0.8, Math.max(2, cy2 - cy1));
      ctx.strokeStyle = '#ef4444'; ctx.fillStyle = p.pe >= p.po ? '#ef4444' : '#7f1d1d';
      ctx.beginPath(); ctx.moveTo(x + cw*0.3, toY(p.ph)); ctx.lineTo(x + cw*0.3, toY(p.pl)); ctx.stroke();
      const py1 = toY(Math.max(p.po, p.pe)), py2 = toY(Math.min(p.po, p.pe));
      ctx.fillRect(x - cw*0.1, py1, cw*0.8, Math.max(2, py2 - py1));
    });
  } else {
    const line = (k, c, lw) => { ctx.strokeStyle=c; ctx.lineWidth=lw; ctx.beginPath(); d.chart.forEach((p,i)=>i?ctx.lineTo(toX(i),toY(p[k])):ctx.moveTo(toX(i),toY(p[k]))); ctx.stroke(); };
    line('ce','#10b981',2.5); line('pe','#ef4444',2.5);
  }

  const usedY = new Array();
  const hLine = (v, c, lbl, dash) => {
    if(!v) return;
    const y = toY(v);
    ctx.setLineDash(dash); ctx.strokeStyle = c; ctx.lineWidth = 1.4;
    ctx.beginPath(); ctx.moveTo(12, y); ctx.lineTo(w - 66, y); ctx.stroke(); ctx.setLineDash(new Array());
    let ly = y + 3;
    while(usedY.some(uy => Math.abs(uy - ly) < 11)) ly += 11;
    usedY.push(ly);
    ctx.fillStyle = c; ctx.font = 'bold 9px sans-serif';
    ctx.fillText(lbl, w - 64, ly);
  };
  hLine(d.sig.ce_mid, '#14b8a6', 'CE-M ' + d.sig.ce_mid, new Array(5, 4));
  hLine(d.sig.pe_mid, '#f43f5e', 'PE-M ' + d.sig.pe_mid, new Array(5, 4));
  if(d.sig.dir !== 0 && d.sig.sl > 0){
    hLine(d.sig.sl, '#f59e0b', 'SL ' + d.sig.sl, new Array(2, 2));
  }

  let lastBx = -999, lastRow = 0;
  (d.sig.markers || new Array()).forEach(m => {
    if(m.idx < 0 || m.idx >= d.chart.length) return;
    // Label on OUTER side of its own leg (31 Dec 14:32: PE STRONG
    // label sat on CE line). Entry leg is the upper line (price
    // cross), old code placed label below the dot = onto the other
    // leg near a cross. Use leg/other_px: if leg point is above
    // other leg on screen, label goes above; else below. Leader
    // line dot->label keeps association clear.
    const _pt = d.chart[m.idx];
    const _legPx = (m.leg && _pt[m.leg] > 0) ? _pt[m.leg] : m.px;
    const _othPx = (m.other_px > 0) ? m.other_px : (m.leg === 'pe' ? _pt.ce : _pt.pe);
    const x = toX(m.idx), y = toY(_legPx);
    const above = _othPx > 0 ? (y <= toY(_othPx)) : !!m.above;
    ctx.fillStyle = m.clr;
    ctx.beginPath(); ctx.arc(x, y, 4.5, 0, Math.PI*2); ctx.fill();
    ctx.font = 'bold 9px sans-serif';
    const tw = ctx.measureText(m.lbl).width + 8;
    const bx = Math.min(Math.max(4, x - tw/2), w - tw - 68);
    if(Math.abs(bx - lastBx) < 62) lastRow = (lastRow + 1) % 3;
    else lastRow = 0;
    lastBx = bx;
    const offset = lastRow * 16;
    const by = above ? Math.max(4, y - 20 - offset) : Math.min(h - 32, y + 7 + offset);
    ctx.strokeStyle = m.clr; ctx.lineWidth = 1.2;
    ctx.beginPath(); ctx.moveTo(x, y); ctx.lineTo(bx + tw/2, above ? by + 14 : by); ctx.stroke();
    ctx.fillStyle = m.clr;
    ctx.fillRect(bx, by, tw, 14);
    ctx.fillStyle = '#ffffff';
    ctx.fillText(m.lbl, bx + 4, by + 10);
  });

  if(!d.stopped){
    const lastI = d.chart.length - 1;
    const lx = toX(lastI), lastPt = d.chart[lastI];
    const pulseR = 4 + (pulsePhase % 2) * 2.5;
    ctx.setLineDash(new Array(3, 3)); ctx.strokeStyle = '#22c55e'; ctx.lineWidth = 1.5;
    ctx.beginPath(); ctx.moveTo(lx, 16); ctx.lineTo(lx, h - 18); ctx.stroke(); ctx.setLineDash(new Array());
    ctx.fillStyle = '#22c55e';
    ctx.beginPath(); ctx.arc(lx, toY(lastPt.ce), pulseR, 0, Math.PI*2); ctx.fill();
    ctx.beginPath(); ctx.arc(lx, toY(lastPt.pe), pulseR, 0, Math.PI*2); ctx.fill();
    ctx.fillRect(Math.max(4, lx - 52), 2, 54, 13);
    ctx.fillStyle = '#052e16'; ctx.font = 'bold 9px sans-serif';
    ctx.fillText('LIVE ' + lastPt.t, Math.max(6, lx - 50), 11);
  }

  if(hoverIdx >= 0 && hoverIdx < d.chart.length){
    const hx = toX(hoverIdx);
    ctx.setLineDash(new Array(2, 2)); ctx.strokeStyle = '#38bdf8';
    ctx.beginPath(); ctx.moveTo(hx, 8); ctx.lineTo(hx, h - 18); ctx.stroke(); ctx.setLineDash(new Array());
  }

  if(showTs) drawTs(d);
  drawStrGamma(d);
  if(d.ui_config && d.ui_config.show_smi === true) drawSmi(d);
  if(autoFollow && hoverIdx < 0) wrap.scrollLeft = wrap.scrollWidth;
}
"""
HTML += """
function drawStrGamma(d){
  const el=document.getElementById('strGammaCv'); if(!el||!d.chart||!d.chart.length) return;
  const wrap=document.getElementById('scrollWrap');
  const w=Math.max(wrap.clientWidth-16, d.chart.length*pxPerBar), h=130;  // same width/x as price+TS panels
  el.width=w; el.height=h; el.style.width=w+'px';
  const ctx=el.getContext('2d'); ctx.clearRect(0,0,w,h);
  // Fixed OptionStar scale -120..+60 (no autoscale), Gamma removed.
  const toX=i=>12+(d.chart.length>1?(i/(d.chart.length-1))*(w-78):0), toY=v=>8+(60-Math.max(-120,Math.min(60,v)))/180*(h-20);  // aligned x with price/TS (was i*pxPerBar, drifted)
  ctx.font='bold 9px sans-serif';
  [60,30,0,-30,-60,-90,-120].forEach(v=>{
    const y=toY(v);
    ctx.strokeStyle=v===0?'#e2e8f0':'#334155'; ctx.lineWidth=v===0?1.5:1;
    ctx.setLineDash(v===0?[]:[2,3]);
    ctx.beginPath(); ctx.moveTo(12,y); ctx.lineTo(w-66,y); ctx.stroke(); ctx.setLineDash([]);
    ctx.fillStyle=v===0?'#e2e8f0':'#94a3b8';
    ctx.fillText((v>0?'+':'')+v, w-62, y+3);
  });
  const line=(key,col)=>{ctx.strokeStyle=col;ctx.lineWidth=2.5;ctx.beginPath();d.chart.forEach((pt,i)=>{const x=toX(i),y=toY(pt[key]||0);i?ctx.lineTo(x,y):ctx.moveTo(x,y);});ctx.stroke();};
  line('ce_str','#10b981'); line('pe_str','#ef4444');
  // Zero-cross triangles, like OptionStar STR markers.
  for(let i=1;i<d.chart.length;i++){
    [['ce_str','#10b981',-1],['pe_str','#ef4444',1]].forEach(([k,col,side])=>{
      const a=d.chart[i-1][k]||0, b=d.chart[i][k]||0;
      if(a<=0&&b>0||a>=0&&b<0){
        const x=toX(i), y=toY(0), up=b>0;
        ctx.fillStyle=col; ctx.beginPath();
        ctx.moveTo(x,y+(up?-7:7)); ctx.lineTo(x-5,y+(up?2:-2)); ctx.lineTo(x+5,y+(up?2:-2));
        ctx.closePath(); ctx.fill();
      }
    });
  }
  const last=d.chart[d.chart.length-1];
  ctx.font='bold 11px sans-serif';
  ctx.fillStyle='#10b981'; ctx.fillText('CE STR '+(last.ce_str??0), w-62, toY(Math.max(-110,Math.min(50,last.ce_str||0)))-6);
  ctx.fillStyle='#ef4444'; ctx.fillText('PE STR '+(last.pe_str??0), w-62, toY(Math.max(-110,Math.min(50,last.pe_str||0)))+14);
  if(hoverIdx>=0&&hoverIdx<d.chart.length){
    const hx=toX(hoverIdx);
    ctx.setLineDash([2,2]); ctx.strokeStyle='#38bdf8';
    ctx.beginPath(); ctx.moveTo(hx,6); ctx.lineTo(hx,h-6); ctx.stroke(); ctx.setLineDash([]);
  }
}
function drawTs(d){
  const cv = document.getElementById('tsCv'), wrap = document.getElementById('scrollWrap');
  if(!cv || !d.chart || d.chart.length < 2) return;
  const w = Math.max(wrap.clientWidth - 16, d.chart.length * pxPerBar), h = 145, dpr = window.devicePixelRatio || 1;
  cv.style.width = w + 'px'; cv.width = w * dpr; cv.height = h * dpr;
  const ctx = cv.getContext('2d'); ctx.setTransform(dpr,0,0,dpr,0,0);
  const toX = i => 12 + (i/(d.chart.length-1))*(w-78);
  const toY = v => 14 + (1 - ((v + 100.0) / 200.0)) * (h - 28);

  const ref = (v, c, dash, lbl) => {
    const y = toY(v);
    ctx.setLineDash(dash); ctx.strokeStyle = c; ctx.lineWidth = 1;
    ctx.beginPath(); ctx.moveTo(12, y); ctx.lineTo(w - 66, y); ctx.stroke(); ctx.setLineDash(new Array());
    ctx.fillStyle = c; ctx.font = 'bold 9px sans-serif'; ctx.fillText(lbl, w - 64, y + 3);
  };
  ref(100, '#64748b', new Array(2, 3), '+100');
  ref(50, '#475569', new Array(2, 3), '+50');
  ref(0,   '#94a3b8', new Array(4, 4), '0');
  ref(-50, '#475569', new Array(2, 3), '-50');
  ref(-100,'#64748b', new Array(2, 3), '-100');

  const tsLine = (k, c) => {
    ctx.strokeStyle = c; ctx.lineWidth = 2; ctx.beginPath();
    d.chart.forEach((p, i) => i ? ctx.lineTo(toX(i), toY(p[k] || 0)) : ctx.moveTo(toX(i), toY(p[k] || 0)));
    ctx.stroke();
  };
  tsLine('ce_ts', '#38bdf8');
  tsLine('pe_ts', '#f43f5e');
  const _lastTs=d.chart[d.chart.length-1];
  ctx.font='bold 11px sans-serif';
  ctx.fillStyle='#38bdf8'; ctx.fillText('CE '+Math.round(_lastTs.ce_ts||0), w-64, Math.max(12,toY(_lastTs.ce_ts||0)-6));
  ctx.fillStyle='#f43f5e'; ctx.fillText('PE '+Math.round(_lastTs.pe_ts||0), w-64, Math.min(h-4,toY(_lastTs.pe_ts||0)+14));

  const y0 = toY(0);
  ctx.font = 'bold 9px sans-serif';
  for(let i = 1; i < d.chart.length; i++){
    const prevC = d.chart[i-1].ce_ts || 0, curC = d.chart[i].ce_ts || 0;
    const prevP = d.chart[i-1].pe_ts || 0, curP = d.chart[i].pe_ts || 0;
    const x = toX(i);
    if(d.chart[i].ce_ts_dot || (d.chart[i].ce_ts_dot === undefined && prevC <= 0 && curC > 0)){
      ctx.fillStyle = '#00d291'; ctx.beginPath(); ctx.arc(x, y0, 4, 0, Math.PI*2); ctx.fill();
      ctx.fillText('CE', x - 6, y0 - 7);
    }
    if(d.chart[i].pe_ts_dot || (d.chart[i].pe_ts_dot === undefined && prevP <= 0 && curP > 0)){
      ctx.fillStyle = '#f54150'; ctx.beginPath(); ctx.arc(x, y0, 4, 0, Math.PI*2); ctx.fill();
      ctx.fillText('PE', x - 6, y0 + 14);
    }
  }

  if(!d.stopped){
    const lx = toX(d.chart.length - 1);
    ctx.setLineDash(new Array(3, 3)); ctx.strokeStyle = '#22c55e'; ctx.lineWidth = 1.5;
    ctx.beginPath(); ctx.moveTo(lx, 6); ctx.lineTo(lx, h - 6); ctx.stroke(); ctx.setLineDash(new Array());
  }

  if(hoverIdx >= 0 && hoverIdx < d.chart.length){
    const hx = toX(hoverIdx);
    ctx.setLineDash(new Array(2, 2)); ctx.strokeStyle = '#38bdf8';
    ctx.beginPath(); ctx.moveTo(hx, 6); ctx.lineTo(hx, h - 6); ctx.stroke(); ctx.setLineDash(new Array());
  }
}
"""
HTML += """
function drawSmi(d){
  const cv = document.getElementById('smiCv'), wrap = document.getElementById('scrollWrap');
  if(!cv || !d.chart || d.chart.length < 2) return;
  const series = ((d.phase1 || {}).smi || {}).series || new Array();
  const byT = {}; series.forEach(p => { byT[p.t] = p; });
  const w = Math.max(wrap.clientWidth - 16, d.chart.length * pxPerBar), h = 110, dpr = window.devicePixelRatio || 1;
  cv.style.width = w + 'px'; cv.width = w * dpr; cv.height = h * dpr;
  const ctx = cv.getContext('2d'); ctx.setTransform(dpr,0,0,dpr,0,0);
  const toX = i => 12 + (i/(d.chart.length-1))*(w-78);
  const zeroY = h/2, amp = h/2 - 20;
  const toY = v => zeroY - Math.max(-1, Math.min(1, v || 0)) * amp;
  ctx.setLineDash(new Array(4, 4)); ctx.strokeStyle = '#94a3b8'; ctx.lineWidth = 1;
  ctx.beginPath(); ctx.moveTo(12, zeroY); ctx.lineTo(w - 66, zeroY); ctx.stroke(); ctx.setLineDash(new Array());
  ctx.fillStyle = '#94a3b8'; ctx.font = 'bold 9px sans-serif';
  ctx.fillText('+1', w - 64, toY(1) + 3); ctx.fillText('0', w - 64, zeroY + 3); ctx.fillText('-1', w - 64, toY(-1) + 3);
  const bw = Math.max(3, Math.min(12, pxPerBar * 0.7));
  d.chart.forEach((pt, i) => {
    const p = byT[pt.t]; if(!p) return;
    const x = toX(i), y = toY(p.bias_ema);
    // Bars from smoothed EMA only, and only beyond +/-30%:
    // neutral minutes are a tiny grey tick, never a flipping bar.
    if(!p.bar_dir){
      ctx.fillStyle = '#64748b';
      ctx.fillRect(x - bw/2, zeroY - 1, bw, 2);
    } else {
      ctx.fillStyle = p.bar_dir > 0 ? '#10b981' : '#ef4444';
      ctx.fillRect(x - bw/2, Math.min(y, zeroY), bw, Math.max(2, Math.abs(zeroY - y)));
    }
    if(p.diamond){
      const dy = y, r = 6;
      ctx.beginPath();
      ctx.moveTo(x, dy - r); ctx.lineTo(x + r, dy); ctx.lineTo(x, dy + r); ctx.lineTo(x - r, dy); ctx.closePath();
      ctx.fillStyle = (p.diamond_dir || 0) > 0 ? '#10b981' : '#ef4444'; ctx.fill();
      ctx.strokeStyle = '#ffffff'; ctx.lineWidth = 1.5; ctx.stroke();
      ctx.fillStyle = '#f59e0b'; ctx.font = 'bold 10px sans-serif';
      const lbl = (p.volume_multiple || 0).toFixed(1) + 'x';
      const ly = (p.diamond_dir || 0) > 0 ? Math.max(10, dy - r - 3) : Math.min(h - 4, dy + r + 11);
      ctx.fillText(lbl, Math.min(Math.max(4, x - 10), w - 92), ly);
    }
  });
  // Bias EMA gold line (OptionStar SMI Bias EMA)
  ctx.strokeStyle = '#f59e0b'; ctx.lineWidth = 2; ctx.beginPath();
  let started = false;
  d.chart.forEach((pt, i) => {
    const p = byT[pt.t]; if(!p) return;
    if(!started){ ctx.moveTo(toX(i), toY(p.bias_ema)); started = true; }
    else ctx.lineTo(toX(i), toY(p.bias_ema));
  });
  ctx.stroke();
  if(!d.stopped){
    const lx = toX(d.chart.length - 1);
    ctx.setLineDash(new Array(3, 3)); ctx.strokeStyle = '#22c55e'; ctx.lineWidth = 1.5;
    ctx.beginPath(); ctx.moveTo(lx, 6); ctx.lineTo(lx, h - 6); ctx.stroke(); ctx.setLineDash(new Array());
  }
  if(hoverIdx >= 0 && hoverIdx < d.chart.length){
    const hx = toX(hoverIdx);
    ctx.setLineDash(new Array(2, 2)); ctx.strokeStyle = '#38bdf8';
    ctx.beginPath(); ctx.moveTo(hx, 6); ctx.lineTo(hx, h - 6); ctx.stroke(); ctx.setLineDash(new Array());
  }
}
const cvEl = document.getElementById('cv'), tsCvEl = document.getElementById('tsCv'), smiCvEl = document.getElementById('smiCv'), tipEl = document.getElementById('tip'), wrapEl = document.getElementById('scrollWrap');
wrapEl.addEventListener('scroll', () => {
  autoFollow = (wrapEl.scrollWidth - wrapEl.clientWidth - wrapEl.scrollLeft) < 80;
});

function handleHover(clientX, clientY){
  if(!latestData || !latestData.chart || latestData.chart.length < 2) return;
  const rect = cvEl.getBoundingClientRect();
  const relX = clientX - rect.left;
  const w = rect.width;
  const frac = Math.min(1, Math.max(0, (relX - 12) / Math.max(1, w - 78)));
  hoverIdx = Math.round(frac * (latestData.chart.length - 1));
  const pt = latestData.chart[hoverIdx];
  const mk = (latestData.sig.markers || new Array()).find(m => Math.abs(m.idx - hoverIdx) <= 1);
  let html = '<b>Time: ' + pt.t + ' IST</b><br><span style="color:#10b981">CE: Rs ' + pt.ce + '</span> | <span style="color:#ef4444">PE: Rs ' + pt.pe + '</span>';
  html += '<br><span style="color:#38bdf8">CE TS: ' + pt.ce_ts + '</span> | <span style="color:#f43f5e">PE TS: ' + pt.pe_ts + '</span>';
  html += '<br><span style="color:#10b981">CE STR: ' + (pt.ce_str??0) + '</span> | <span style="color:#ef4444">PE STR: ' + (pt.pe_str??0) + '</span> (optional)';
  const _smiPt = (((latestData.phase1 || {}).smi || {}).series || new Array()).find(p => p.t === pt.t);
  if(_smiPt && latestData.ui_config && latestData.ui_config.show_smi === true){ const _cs = Math.round(_smiPt.call_share ?? 50); html += '<br><span style="color:#f59e0b">SMI EMA ' + (_smiPt.bias_pct >= 0 ? '+' : '') + _smiPt.bias_pct + '% | Call ' + _cs + '% / Put ' + (100 - _cs) + '% | Vol ' + (_smiPt.volume_multiple || 0).toFixed(1) + 'x' + (_smiPt.diamond ? ' &#9670;' : '') + '</span>'; }
  if(mk){
    const rPts = (mk.sl - mk.entry).toFixed(1);
    html += '<br><span style="color:#a855f7"><b>' + mk.lbl + '</b> (' + mk.t + ')</span><br>Entry: <b>Rs ' + mk.entry + '</b> | SL: <b style="color:#f59e0b">Rs ' + mk.sl + ' (' + rPts + 'p)</b>';
  } else if(latestData.sig.dir !== 0){
    html += '<br>Entry: <b>Rs ' + latestData.sig.entry + '</b> | SL: <b style="color:#f59e0b">Rs ' + latestData.sig.sl + ' (' + latestData.sig.sl_pts + 'p)</b>';
  } else {
    html += '<br>Entry: <b>--</b> | SL: <b>--</b>';
  }
  tipEl.innerHTML = html;
  tipEl.style.display = 'block';
  tipEl.style.left = Math.min(window.innerWidth - 195, Math.max(8, clientX + 10)) + 'px';
  tipEl.style.top = Math.max(8, clientY - 82) + 'px';
  draw(latestData);
}
new Array(cvEl, tsCvEl, smiCvEl).forEach(el => { if(!el) return;
  el.addEventListener('mousemove', e => handleHover(e.clientX, e.clientY));
  el.addEventListener('touchstart', e => { if(e.touches.item(0)) handleHover(e.touches.item(0).clientX, e.touches.item(0).clientY); }, {passive:true});
  el.addEventListener('touchmove', e => { if(e.touches.item(0)) handleHover(e.touches.item(0).clientX, e.touches.item(0).clientY); }, {passive:true});
  el.addEventListener('mouseleave', () => { hoverIdx = -1; tipEl.style.display = 'none'; if(latestData) draw(latestData); });
});
"""
HTML += """
let _pollBusy=false;
async function poll(){
  if(_pollBusy) return; _pollBusy=true;
  try{
    pulsePhase += 1;
    const d = await (await fetch('/api/state')).json();
    { const _ctx=d.data_context||{};
      const _mismatch=_ctx.index && !_ctx.pending && (_ctx.index!==d.index || Number(_ctx.strike||0)!==Number(d.selected_strike||0) || (_ctx.exp&&d.selected_exp&&_ctx.exp!==d.selected_exp));
      if(_mismatch){ d.chart=new Array(); d.pnl={history:new Array()}; d.phase1={};
        d.sig={status:'⏸ WAIT [STRIKE DATA MISMATCH: header '+d.index+' '+d.selected_strike+' vs data '+_ctx.index+' '+_ctx.strike+' - no trades]',bg:'#991b1b',dir:0,ce_mid:0,pe_mid:0,pills:new Array(),markers:new Array()};
        d.ce_ltp=0; d.pe_ltp=0; d.data_warning='STRIKE DATA MISMATCH BLOCKED - old strike panels/trades hidden'; } }
    document.getElementById('upd').innerText = d.last_update;
    document.getElementById('spotTxt').innerText = d.index + ' ' + d.spot.toFixed(2);

    const zs = document.getElementById('zoneStrip');
    if(d.zone_alert){
      zs.style.display = 'flex';
      zs.innerText = d.zone_alert;
    } else {
      zs.style.display = 'none';
    }

    const isSx = d.index === 'SENSEX';
    document.getElementById('idx').value = d.index;
    document.getElementById('nLots').disabled = isSx;
    document.getElementById('sLots').disabled = !isSx;
    document.getElementById('autoStChk').checked = Boolean(d.auto_strike);

    isStopped = Boolean(d.stopped);
    const ssBtn = document.getElementById('stopStartBtn');
    if(isStopped){
      ssBtn.innerText = 'START';
      ssBtn.style.background = '#16a34a';
    } else {
      ssBtn.innerText = 'STOP';
      ssBtn.style.background = '#dc2626';
    }

    const rb = document.getElementById('rotBadge');
    rb.innerText = 'NEXT: ' + (d.next_prod || 'INTRA') + ' (' + (d.strike_trade_count || 0) + '/2)';
    rb.style.background = (d.next_prod === 'MARGIN') ? '#7e22ce' : '#0f766e';
"""
HTML += """
    autoOn = d.auto_trade; scalpOn = d.scalp_on;
    const ms = document.getElementById('modeStrip'), ml = document.getElementById('modeLabel');
    const ab = document.getElementById('autoBtn'), sb = document.getElementById('scalpBtn');
    if(autoOn){
      ms.style.background = '#065f46'; ms.style.color = '#ecfdf5';
      ml.innerText = 'LIVE TRADE MODE - REAL DHAN ORDERS (' + (isSx ? d.sensex_lots + ' S-Lot' : d.nifty_lots + ' N-Lot') + ')';
      ab.innerText = 'LIVE: ON'; ab.style.background = '#16a34a';
      document.getElementById('pnlTitle').innerText = 'LIVE NET P&L (PTS / RS)';
      document.getElementById('ledgerTitle').innerText = 'LIVE TRADES & P&L LEDGER:';
    } else {
      ms.style.background = '#1e3a8a'; ms.style.color = '#dbeafe';
      ml.innerText = 'PAPER TRADE MODE - SIMULATED P&L ONLY (NO REAL ORDERS)';
      ab.innerText = 'PAPER (GO LIVE)'; ab.style.background = '#334155';
      document.getElementById('pnlTitle').innerText = 'PAPER NET P&L (PTS / RS)';
      document.getElementById('ledgerTitle').innerText = 'PAPER TRADES & P&L LEDGER:';
    }

    sb.innerText = scalpOn ? ('SCALP: ON (' + d.scalp_pts + 'pt)') : 'GAMMA/TREND: ON';
    sb.style.background = scalpOn ? '#059669' : '#7e22ce';

    const b = document.getElementById('banner');
    b.style.background = d.sig.bg; b.firstElementChild.innerText = String(d.sig.status||'').replace(/^(\\[[^\\]]+\\])(?:\\s+\\[[^\\]]+\\])+/, '$1');
    const _stKey=String(d.sig.status||'').replace(/\([+-]?[0-9.]+p\)/,'');
    if(_stKey !== lastStatus){
      if(_stKey.includes('BUY') && !lastStatus.includes('BUY')) beep(980, 0.25);
      else if(lastStatus.includes('BUY') && !_stKey.includes('BUY')) beep(440, 0.25);
      lastStatus = _stKey;
    }

    const slEl = document.getElementById('slKpi');
    if(d.sig.dir !== 0){
      slEl.innerText = 'Rs ' + d.sig.entry + ' / Rs ' + d.sig.sl + ' (' + (d.sig.sl_pts >= 0 ? '+' : '') + d.sig.sl_pts + 'p)';
      slEl.style.color = d.sig.sl_pts >= 0 ? '#10b981' : '#f59e0b';
    } else {
      slEl.innerText = 'NO OPEN TRADE';
      slEl.style.color = '#94a3b8';
    }
"""
HTML += """
    const p = d.pnl || {};
    const pk = document.getElementById('pnlKpi');
    pk.innerText = ((p.net_pts||0)>=0?'+':'') + (p.net_pts||0).toFixed(1) + ' pts (Rs ' + (p.net_rs||0) + ')';
    pk.style.color = (p.net_pts||0) >= 0 ? '#10b981' : '#ef4444';
    document.getElementById('wlKpi').innerText = (p.wins||0) + 'W / ' + (p.losses||0) + 'L - Open Rs ' + (p.open_rs||0);
    const _sg=d.sig||{};
    const _trail=(_sg.trail_sl||p.trail_sl||0), _next=(_sg.trail_next_step_sl||p.trail_next_step_sl||0), _npeak=(_sg.trail_next_peak||p.trail_next_peak||0);
    const _swing=(_sg.swing_sl||0), _src=(_sg.sl_source||'-');
    document.getElementById('trailInPnl').innerText = (_sg.target_px>0 ? ('Target '+_sg.target_pct+'%: Rs '+_sg.target_px.toFixed(2)+' | SL: Rs '+_trail.toFixed(2)+' ('+_src+') | Locked '+((_sg.locked_pts||0)>=0?'+':'')+(_sg.locked_pts||0)+'p'+(_sg.trail_active?(' | TREND TRAIL ON next SL Rs '+(_next||0).toFixed(2)+' at peak Rs '+(_npeak||0).toFixed(2)):(_sg.trade_trail?' | Trend trail at target':' | Fixed target'))) : (_trail>0 ? ('Swing SL: Rs '+_swing.toFixed(2)+' | Trail SL: Rs '+_trail.toFixed(2)+' | Locked '+((_sg.locked_pts||p.locked_pts||0)>=0?'+':'')+(_sg.locked_pts||p.locked_pts||0)+'p | Source: '+_src+' | Next 10% SL: Rs '+_next.toFixed(2)+' at Peak Rs '+_npeak.toFixed(2)) : 'Swing SL: - | Trail SL: - | Next 10% SL: -'));
    const _co=(d.ce_open||((d.chart||[])[0]||{}).co||0), _po=(d.pe_open||((d.chart||[])[0]||{}).po||0);
    const _cc=_co>d.ce_ltp?'#10b981':'#ef4444', _pc=_po>d.pe_ltp?'#10b981':'#ef4444';
    const _ce=document.getElementById('ceKpi'), _pe=document.getElementById('peKpi');
    _ce.innerText='Rs '+d.ce_ltp.toFixed(2)+' '+(_co>d.ce_ltp?'\u25BC':'\u25B2')+' (Open '+_co.toFixed(2)+') / Rs '+d.sig.ce_mid.toFixed(2); _ce.style.color=_cc;
    _pe.innerText='Rs '+d.pe_ltp.toFixed(2)+' '+(_po>d.pe_ltp?'\u25BC':'\u25B2')+' (Open '+_po.toFixed(2)+') / Rs '+d.sig.pe_mid.toFixed(2); _pe.style.color=_pc;
    const _ui=d.ui_config||{}; applyProfiles(_ui.show_dex===true,_ui.show_dom===true); applySmi(_ui.show_smi===true); applyCpr(_ui.show_cpr===true);

    const es = document.getElementById('exp'), ss = document.getElementById('st');
    const expKey = d.expiries.join(',');
    if(d.expiries.length && es.dataset.k !== expKey){
      es.dataset.k = expKey;
      es.innerHTML = d.expiries.map(x=>'<option>'+x+'</option>').join('');
    }
    if(d.selected_exp && document.activeElement !== es) es.value = d.selected_exp;

    const stKey = d.strikes.join(',');
    if(d.strikes.length && ss.dataset.k !== stKey){
      ss.dataset.k = stKey;
      ss.innerHTML = d.strikes.map(x=>'<option>'+x+'</option>').join('');
    }
    if(d.selected_strike && document.activeElement !== ss) ss.value = String(d.selected_strike);

    // Full-day history ledger; save snapshot so restart/redeploy still
    // shows previous trades before reconnect (same date/index/strike/exp).
    let _hist=p.history||new Array(), _histSaved=false;
    const _istDate=new Date().toLocaleDateString('en-CA',{timeZone:'Asia/Kolkata'});
    const _histKey=_istDate+'|'+d.index+'|'+d.selected_strike+'|'+d.selected_exp;
    try{
      if(_hist.length){ localStorage.setItem('ot_trade_history',JSON.stringify({key:_histKey,history:_hist})); }
      else{ const _sv=JSON.parse(localStorage.getItem('ot_trade_history')||'null');
        if(_sv && _sv.key===_histKey && (_sv.history||[]).length){ _hist=_sv.history; _histSaved=true; } }
    }catch(e){}
    document.getElementById('ledgerTitle').innerText='FULL-DAY TRADE HISTORY (09:15 replay'+(_histSaved?', saved snapshot':'')+') · '+_hist.length+' trades · Live budget '+(p.live_trades||0)+'/'+((p.max_trades_live===0)?'∞':(p.max_trades_live??3))+' · History max '+((p.max_trades_history===0)?'∞':(p.max_trades_history??0))+' · Entry till '+(p.entry_until||'15:15')+' from '+(p.live_from||'09:15')+' · REPLAY = before live start, not counted in budget:';
    document.getElementById('pnlBody').innerHTML = _hist.map(t=>'<tr><td>'+t.in_t+(t.replay?' <span style="color:#f59e0b;font-weight:800">REPLAY</span>':'')+'</td><td>'+t.out_t+'</td><td><b>'+t.side+'</b></td><td>Rs '+t.in_px+'</td><td>Rs '+t.out_px+'</td><td style="color:#10b981">Rs '+(t.target_px||'-')+(t.target_pct!=null?' ('+t.target_pct+'%'+(t.target_pct===0?(t.trade_trail?' trail ON':' OFF'):'')+')':'')+'</td><td style="color:#f59e0b">Rs '+t.sl_px+' ('+t.sl_p+'p)</td><td style="color:'+(t.pts>=0?'#10b981':'#ef4444')+'"><b>'+(t.pts>=0?'+':'')+t.pts+'</b></td><td style="color:'+(t.rs>=0?'#10b981':'#ef4444')+'"><b>Rs '+t.rs+'</b></td><td>'+t.tag+(t.peak?('<br>Peak Rs '+t.peak+' | Trail Rs '+t.trail_sl+' | Locked '+(t.locked_pts>=0?'+':'')+t.locked_pts+'p (Rs '+t.locked_rs+')'):'')+'</td></tr>').join('') || '<tr><td colspan="10" style="color:var(--sub)">No trades yet today</td></tr>';
    document.getElementById('pills').innerHTML = (d.sig.pills||new Array()).map(x=>'<span class="pill" style="background:'+x.clr+'">'+x.t+' - '+x.txt+'</span>').join('');
    document.getElementById('logs').innerHTML = (d.order_logs||new Array()).join('<br>');
    const ph = d.phase1 || {};
    const mt = ph.multitrend || {}, mk = ph.market_trend || {}, st = ph.straddle || {};
    const dotHtml = ds => (ds||'RRRRR').split('').map(c=>'<span style="color:'+(c==='G'?'#10b981':'#ef4444')+'">&#9679;</span>').join('');
    const trendColor = l => l==='BULLISH' ? '#10b981' : (l==='BEARISH' ? '#ef4444' : '#94a3b8');
    const mtEl = document.getElementById('mtLbl'); mtEl.innerText = mt.label||'NEUTRAL'; mtEl.style.color = trendColor(mt.label);
    document.getElementById('ceDots').innerHTML = dotHtml(mt.ce_dots);
    document.getElementById('peDots').innerHTML = dotHtml(mt.pe_dots);
    document.getElementById('ceGR').innerText = (mt.ce_green||0)+'G/'+(mt.ce_red||0)+'R';
    document.getElementById('peGR').innerText = (mt.pe_green||0)+'G/'+(mt.pe_red||0)+'R';
    const mkEl = document.getElementById('mktLbl'); mkEl.innerText = mk.label||'NEUTRAL'; mkEl.style.color = trendColor(mk.label);
    document.getElementById('mktConf').innerText = (mk.confidence_pct||50)+'%';
    document.getElementById('strVal').innerText = (st.value||0).toFixed(2);
    document.getElementById('strTloc').innerText = (st.tloc||0).toFixed(2);
    document.getElementById('strTrend').innerText = st.trend||'FLAT';
    document.getElementById('strRaise').innerText = st.raise_flag||'NONE';
    document.getElementById('mktVotes').innerText = (mk.votes||new Array()).map(v=>v.name+': '+(v.vote>0?'+':'')+v.vote).join(' | ');
    // Phase 2 simple view fields
    const lg = ph.legs || {};
    const _cl=document.getElementById('callLast'), _pl=document.getElementById('putLast');
    _cl.innerText=(lg.ce_last!=null?lg.ce_last:(d.ce_ltp||0)).toFixed(2)+' '+(lg.ce_arrow_vs_open||(((lg.ce_open||d.ce_open||0)>(d.ce_ltp||0))?'\u25BC':'\u25B2')); _cl.style.color=((lg.ce_open||d.ce_open||0)>(d.ce_ltp||0))?'#10b981':'#ef4444';
    _pl.innerText=(lg.pe_last!=null?lg.pe_last:(d.pe_ltp||0)).toFixed(2)+' '+(lg.pe_arrow_vs_open||(((lg.pe_open||d.pe_open||0)>(d.pe_ltp||0))?'\u25BC':'\u25B2')); _pl.style.color=((lg.pe_open||d.pe_open||0)>(d.pe_ltp||0))?'#10b981':'#ef4444';
    document.getElementById('callPoc').innerText = (ph.ce_poc||0).toFixed(2)+' ('+((ph.poc_method||{}).ce||'candle')+')';
    document.getElementById('putPoc').innerText = (ph.pe_poc||0).toFixed(2)+' ('+((ph.poc_method||{}).pe||'candle')+')';
    const pw = ph.power || {};
    const fmtPow = v => (v||0).toLocaleString('en-IN');
    const cpEl = document.getElementById('callPow'), ppEl = document.getElementById('putPow');
    cpEl.innerText = fmtPow(pw.call_power);
    ppEl.innerText = fmtPow(pw.put_power);
    const powSentTxt = pw.sentiment || 'Neutral';
    document.getElementById('powSent').innerText = powSentTxt;
    // Power box colour/blink by market structure: Put Buyers/Call Sellers = red, Call Buyers/Put Sellers = green
    const powCard = document.getElementById('powerCard');
    const powCls = (powSentTxt==='Put Buyers Strong'||powSentTxt==='Call Sellers Strong') ? 'red'
                 : (powSentTxt==='Call Buyers Strong'||powSentTxt==='Put Sellers Strong') ? 'green' : 'neutral';
    powCard.className = 'kpi simple-card power-card ' + powCls;
    cpEl.style.color = powCls==='neutral' ? ((pw.call_power||0)>=0 ? '#10b981' : '#ef4444') : '#ffffff';
    ppEl.style.color = powCls==='neutral' ? ((pw.put_power||0)>=0 ? '#10b981' : '#ef4444') : '#ffffff';
    document.getElementById('powHistBody').innerHTML = (pw.history||new Array()).slice(0,10).map(h=>'<tr><td>'+h.time+'</td><td style="color:'+((h.call_power||0)>=0?'#10b981':'#ef4444')+'"><b>'+fmtPow(h.call_power)+'</b> <span style="color:var(--sub);font-size:10px">('+((h.call_change_pct||0)>=0?'+':'')+(h.call_change_pct||0)+'%)</span></td><td style="color:'+((h.put_power||0)>=0?'#10b981':'#ef4444')+'"><b>'+fmtPow(h.put_power)+'</b> <span style="color:var(--sub);font-size:10px">('+((h.put_change_pct||0)>=0?'+':'')+(h.put_change_pct||0)+'%)</span></td><td>'+h.sentiment+'</td></tr>').join('') || '<tr><td colspan="4" style="color:var(--sub)">No data yet</td></tr>';
    const cvd = ph.cvd || {};
    const cvdCeEl=document.getElementById('cvdCe'), cvdPeEl=document.getElementById('cvdPe');
    cvdCeEl.innerText=fmtPow(cvd.ce); cvdCeEl.style.color=(cvd.ce||0)>=0?'#10b981':'#ef4444';
    cvdPeEl.innerText=fmtPow(cvd.pe); cvdPeEl.style.color=(cvd.pe||0)>=0?'#10b981':'#ef4444';
    document.getElementById('cvdCeCh').innerText='(5m '+((cvd.ce_change_5||0)>=0?'+':'')+fmtPow(cvd.ce_change_5)+' '+(cvd.ce_trend||'FLAT')+')';
    document.getElementById('cvdPeCh').innerText='(5m '+((cvd.pe_change_5||0)>=0?'+':'')+fmtPow(cvd.pe_change_5)+' '+(cvd.pe_trend||'FLAT')+')';
    const csEl=document.getElementById('cvdSignal'); const csLbl=cvd.signal_label||'WAIT';
    csEl.innerText='CVD: '+csLbl+(cvd.label_since?' (since '+cvd.label_since+')':'');
    csEl.style.color=csLbl==='BUY CALL'?'#10b981':(csLbl==='BUY PUT'?'#ef4444':'#94a3b8');
    csEl.style.animation=csLbl==='WAIT'?'none':'cvdBlinkRed 1s step-start infinite';
    const smi = ph.smi || {};
    const smiEl = document.getElementById('smiStrong');
    const smiCall = Math.round(smi.call_share ?? 50), smiPut = 100 - smiCall;
    const smiShare = smi.strong_dir === 1 ? ('Call ' + smiCall + '%') : ('Put ' + smiPut + '%');
    if(smi.strong_dir === 1 || smi.strong_dir === -1){
      smiEl.className = smi.strong_dir === 1 ? 'strong-ce' : 'strong-pe';
      smiEl.innerText = '\u25C6 ' + smi.label + ' \u00B7 ' + smiShare + ' of straddle \u00B7 ' + (smi.diamond_multiple || smi.volume_multiple || 0).toFixed(1) + 'x \u25C6 HOLD';
    } else {
      smiEl.className = '';
      smiEl.style.color = (smi.bias_pct || 0) > 0 ? '#10b981' : ((smi.bias_pct || 0) < 0 ? '#ef4444' : '#94a3b8');
      smiEl.innerText = 'SMI: ' + ((smi.bias_pct || 0) >= 0 ? 'Call bias +' : 'Put bias ') + (smi.bias_pct || 0) + '% \u00B7 Call ' + smiCall + '% / Put ' + smiPut + '%';
    }
    document.getElementById('smiLbl').innerText = 'Bias ' + ((smi.bias_pct || 0) >= 0 ? '+' : '') + (smi.bias_pct || 0) + '% | Call ' + smiCall + '% / Put ' + smiPut + '%' + (smi.diamond ? ' | \u25C6 ' + (smi.volume_multiple || 0).toFixed(1) + 'x' : '');
    const cpr = ph.cpr || {};
    const cprEl = document.getElementById('cprMain');
    if(cpr.pivot > 0){
      cprEl.innerText = 'CPR ' + cpr.width_class + ' (' + cpr.width + ' pts) | Mode: ' + cpr.mode + ' | Price ' + cpr.position + ' CPR | TC ' + cpr.tc.toFixed(2) + ' | Pivot ' + cpr.pivot.toFixed(2) + ' | BC ' + cpr.bc.toFixed(2);
      cprEl.style.color = cpr.mode === 'SCALPING' ? '#f59e0b' : (cpr.mode === 'TRENDING' ? (cpr.bias === 'BULLISH' ? '#10b981' : '#ef4444') : '#94a3b8');
      document.getElementById('cprRule').innerText = 'Entry: ' + (cpr.entry_rule || '') + ' | Exit: ' + (cpr.exit_rule || '') + ' | Source: ' + (cpr.source || '');
      const _setIf = (id, v) => { const el = document.getElementById(id); if(el && document.activeElement !== el && !el.value && v > 0) el.value = v; };
      _setIf('cprH', cpr.prev_high); _setIf('cprL', cpr.prev_low); _setIf('cprC', cpr.prev_close);
    } else {
      cprEl.innerText = 'CPR: WAIT - no prev day data';
      cprEl.style.color = '#94a3b8';
      document.getElementById('cprRule').innerText = cpr.entry_rule || 'Enter Prev Day H/L/C below';
    }
    const ca = ph.cvd_alert || {};
    const caEl = document.getElementById('cvdAlert');
    if(ca.active && ca.id && ca.id !== cvdDismissedId){
      cvdAlertId = ca.id;
      document.getElementById('cvdAlertTxt').innerText = ca.message || '';
      caEl.className = ca.direction === 'above' ? 'above' : 'below';
      caEl.style.display = 'flex';
    } else {
      caEl.style.display = 'none';
    }
    const ra = ph.retest_alert || {};
    const raEl = document.getElementById('retestAlert');
    if(ra.active && ra.id && ra.id !== retestDismissedId){
      retestAlertId = ra.id;
      document.getElementById('retestAlertTxt').innerText = ra.message || '';
      raEl.className = ra.colour === 'green' ? 'green' : 'red';
      raEl.style.display = 'flex';
    } else {
      raEl.style.display = 'none';
    }
    document.getElementById('strikeBody').innerHTML = (ph.strike_table||new Array()).map(r=>'<tr'+(r.selected?' style="font-weight:800"':'')+'><td>'+r.strike+(r.selected?' *':'')+'</td><td><span style="color:'+((r.ce_ltp_colour||r.ce_colour)==='green'?'#10b981':'#ef4444')+'"><b>'+(r.ce_ltp||0).toFixed(2)+' '+(r.ce_arrow_vs_open||r.ce_arrow||'')+'</b></span> / <span style="color:'+(r.ce_colour==='green'?'#10b981':'#ef4444')+'">'+(r.ce_sellers_sl||0).toFixed(2)+' '+(r.ce_arrow||'')+'</span></td><td>'+dotHtml(r.ce_dots)+'</td><td><span style="color:'+((r.pe_ltp_colour||r.pe_colour)==='green'?'#10b981':'#ef4444')+'"><b>'+(r.pe_ltp||0).toFixed(2)+' '+(r.pe_arrow_vs_open||r.pe_arrow||'')+'</b></span> / <span style="color:'+(r.pe_colour==='green'?'#10b981':'#ef4444')+'">'+(r.pe_sellers_sl||0).toFixed(2)+' '+(r.pe_arrow||'')+'</span></td><td>'+dotHtml(r.pe_dots)+'</td><td>'+(r.meter||0).toFixed(2)+'</td></tr>').join('');
    const sr=ph.simple_rule||{}; const srEl=document.getElementById('simpleRule');
    const _srCe=sr.ce||{},_srPe=sr.pe||{};
    srEl.innerText='SIMPLE BUY (Price cross + TS>0, STR optional): '+(sr.label||'WAIT')+' | CE STR '+(_srCe.str??0)+' TS '+(_srCe.ts??0)+' x'+(_srCe.ts_streak??0)+' Gamma '+(_srCe.gamma??0)+' | PE STR '+(_srPe.str??0)+' TS '+(_srPe.ts??0)+' x'+(_srPe.ts_streak??0)+' Gamma '+(_srPe.gamma??0)+' | Target '+(sr.target_pct_next??10)+'%'+(((sr.config||{}).trail_mode??'trend')==='trend'?((sr.target_pct_next??10)===0?' (trail ON from entry)':' (trail activation, every trade)'):((sr.target_pct_next??10)===0?' (OFF/manual)':(sr.range_bound?' (range)':'')))+' | SL '+((sr.config||{}).sl_pct??8)+'% | Trail '+((sr.config||{}).trail_mode??'trend')+' '+((sr.config||{}).trail_step_pct??5)+'% steps';
    const _mp=d.manual_poc||ph.manual_poc||{};
    { const _saved=_mpMap()[_mpKey(d)];
      if(_saved && (_saved.ce>0||_saved.pe>0) && ((_saved.ce>0&&!(_mp.ce>0))||(_saved.pe>0&&!(_mp.pe>0)))){
        const _pk=_mpKey(d)+'|'+(_saved.ce||0)+'|'+(_saved.pe||0);
        if(_manualPocPostedKey!==_pk){ _manualPocPostedKey=_pk; _postManualPoc(_saved.ce||0,_saved.pe||0,false); } }
      else if((_mp.ce>0||_mp.pe>0) && !_saved){ _mpSaveMap(_mp.ce||0,_mp.pe||0); } }
    if(Date.now()-_manualPocEditTs>10000)
    [['manualCePoc',_mp.ce],['manualPePoc',_mp.pe]].forEach(([id,v])=>{ const el=document.getElementById(id); if(el&&document.activeElement!==el) el.value=(v>0?v:''); });
    const _mpSt=document.getElementById('manualPocStatus');
    if(_mpSt) _mpSt.innerText=(_mp.ce>0||_mp.pe>0)?('POC ALERT ONLY: CALL '+(_mp.ce||'auto')+' / PUT '+(_mp.pe||'auto')+' - below POC discounted, entry allowed'):'POC optional (auto) - alert only, entry not blocked';
    const _sc=d.simple_config||sr.config||{}; [['simpleTgtPct',_sc.target_pct],['simpleTgtSmallPct',_sc.target_pct_small],['simpleSlPct',_sc.sl_pct],['simpleTrailMode',_sc.trail_mode],['simpleTrailStepPct',_sc.trail_step_pct],['simpleMaxHist',_sc.max_trades_history],['simpleMaxLive',_sc.max_trades_live],['simpleEntryUntil',_sc.entry_until]].forEach(([id,v])=>{ const el=document.getElementById(id); if(el&&v!=null&&document.activeElement!==el) el.value=v; });
    srEl.style.color=sr.strong_dir===1?'#10b981':(sr.strong_dir===-1?'#ef4444':'#94a3b8');
    const dw=document.getElementById('dataWarn'); const dwTxt=d.data_warning||((ph.data_quality||{}).warning||'');
    if(dwTxt){dw.style.display='block';dw.innerText='⚠️ '+dwTxt;}else dw.style.display='none';
    const dirEl=document.getElementById('dirBig'); dirEl.innerText=ph.direction||'WAIT';
    dirEl.style.color=(ph.direction||'').startsWith('CALL')?'#10b981':((ph.direction||'').startsWith('PUT')?'#ef4444':'#94a3b8');
    document.getElementById('strZero').innerText=((ph.str_zero||{}).value||0).toFixed(2);
    document.getElementById('pocHist').innerText='POC History: '+(ph.poc_history||new Array()).map(h=>h.time+' CALL '+h.call_poc+' PUT '+h.put_poc+' TLOC '+h.tloc).join(' | ');
    const rk=d.risk||{}; document.getElementById('riskLine').innerText='Auto 1 lot | Max 3 trades | Stop 2 losses | Daily stop -2500'+(rk.blocked?' | BLOCKED: '+rk.reason:'')+' | Base strike '+(d.base_strike||'-');
    const aw=document.getElementById('authWarn'); if(d.auth_warning){aw.style.display='block';aw.innerText='⚠️ '+d.auth_warning;} else aw.style.display='none';
    const dexRows = (rows,col) => (rows||new Array()).map(r=>'<div style="display:flex;align-items:center;gap:6px"><span style="width:52px;text-align:right">'+(r.price||0).toFixed(2)+'</span><span style="flex:1;background:var(--bar);height:9px;border-radius:3px"><span style="display:block;height:9px;border-radius:3px;background:'+col+';width:'+Math.min(100,(r.pct||0)*3)+'%"></span></span><span style="width:86px">'+fmtPow(r.volume)+' ('+(r.pct||0)+'%)</span></div>').join('') || '<div style="color:var(--sub)">No data</div>';
    const dx = ph.dex || {};
    document.getElementById('dexCe').innerHTML = dexRows(dx.ce,'#14b8a6') + '<div style="color:var(--sub);margin-top:2px">POC '+(dx.ce_poc||0).toFixed(2)+' | Total Vol '+fmtPow(dx.ce_total_vol)+'</div>';
    document.getElementById('dexPe').innerHTML = dexRows(dx.pe,'#f43f5e') + '<div style="color:var(--sub);margin-top:2px">POC '+(dx.pe_poc||0).toFixed(2)+' | Total Vol '+fmtPow(dx.pe_total_vol)+' | Net CE-PE '+fmtPow(dx.net)+'</div>';
    const dm = ph.dom || {};
    document.getElementById('domLbl').innerText = dm.label || 'DOM (approx, 15m candle volume split)';
    const domRow = (lbl,buy,sell) => { const tot=(buy||0)+(sell||0); const bp=tot?Math.round(100*(buy||0)/tot):50; return '<div style="margin-top:3px"><b>'+lbl+'</b> Buy '+fmtPow(buy)+' / Sell '+fmtPow(sell)+' (Net '+fmtPow((buy||0)-(sell||0))+')</div><div style="display:flex;height:9px;border-radius:3px;overflow:hidden;background:#ef4444"><span style="display:block;height:9px;background:#10b981;width:'+bp+'%"></span></div>'; };
    document.getElementById('domBox').innerHTML = domRow('CE',dm.ce_buy_vol,dm.ce_sell_vol) + domRow('PE',dm.pe_buy_vol,dm.pe_sell_vol) + '<div style="color:var(--sub);margin-top:2px">Last '+(dm.bars||0)+' candles, direction split - not real depth</div>';
    draw(d);
  }catch(e){} finally{ _pollBusy=false; }
}
setInterval(poll, 1000); poll();
"""
HTML += '<' + '/script><' + '/body><' + '/html>'

@app.route("/")
def home():
    return render_template_string(HTML)

threading.Thread(target=worker, daemon=True).start()
threading.Thread(target=fast_quote_worker, daemon=True).start()

if __name__ == "__main__":
    app.run(host="0.0.0.0", port=int(os.environ.get("PORT", 5000)), debug=False)
