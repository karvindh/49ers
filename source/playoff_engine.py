#!/usr/bin/env python3
"""Live NFL Playoff Seeding, #1 Seed Monte Carlo Simulator, Betting Odds, and Super Bowl Bracket Engine.

Pure Python 3 standard library module imported by fetch_and_build.py.
Fetches live 2026 NFL standings, FPI ratings, full-season schedule & DraftKings game odds,
DraftKings futures, ESPN Matchup Predictor probabilities, and caches official NFL team logos
as self-contained data URIs (100% offline & Drive Preview compliant).
"""
from __future__ import annotations

import base64
import hashlib
import json
import math
import random
import re
import sys
import time
import urllib.request
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timezone
from pathlib import Path
from zoneinfo import ZoneInfo

PT = ZoneInfo("America/Los_Angeles")
USER_AGENT = (
    "Mozilla/5.0 (Macintosh; Intel Mac OS X 10_15_7) "
    "AppleWebKit/537.36 (KHTML, like Gecko) Chrome/131.0.0.0 Safari/537.36"
)

SEASON_YEAR = 2026
SIM_TRIALS = 10000
HOME_FIELD_PTS = 2.2
SPREAD_K = 0.146  # Calibrated NFL logistic slope (spread -> win prob)

# Official NFL Stadium coordinates & roof types (keyed by home team abbreviation)
STADIUM_COORDS: dict[str, tuple[float, float, str]] = {
    "ARI": (33.5276, -112.2626, "Retractable Roof"),
    "ATL": (33.7554, -84.4008, "Retractable Roof"),
    "BAL": (39.2780, -76.6227, "Outdoor"),
    "BUF": (42.7738, -78.7870, "Outdoor"),
    "CAR": (35.2258, -80.8528, "Outdoor"),
    "CHI": (41.8623, -87.6167, "Outdoor"),
    "CIN": (39.0955, -84.5161, "Outdoor"),
    "CLE": (41.5061, -81.6995, "Outdoor"),
    "DAL": (32.7473, -97.0945, "Retractable Roof"),
    "DEN": (39.7439, -105.0201, "Outdoor"),
    "DET": (42.3400, -83.0456, "Indoor Dome"),
    "GB":  (44.5013, -88.0622, "Outdoor"),
    "HOU": (29.6847, -95.4107, "Retractable Roof"),
    "IND": (39.7601, -86.1639, "Retractable Roof"),
    "JAX": (30.3239, -81.6373, "Outdoor"),
    "KC":  (39.0489, -94.4839, "Outdoor"),
    "LAC": (33.9535, -118.3390, "Indoor / Canopy"),
    "LAR": (33.9535, -118.3390, "Indoor / Canopy"),
    "LV":  (36.0909, -115.1833, "Indoor Dome"),
    "MIA": (25.9580, -80.2389, "Outdoor"),
    "MIN": (44.9736, -93.2575, "Indoor Dome"),
    "NE":  (42.0909, -71.2643, "Outdoor"),
    "NO":  (29.9511, -90.0812, "Indoor Dome"),
    "NYG": (40.8128, -74.0742, "Outdoor"),
    "NYJ": (40.8128, -74.0742, "Outdoor"),
    "PHI": (39.9008, -75.1675, "Outdoor"),
    "PIT": (40.4468, -80.0158, "Outdoor"),
    "SEA": (47.5952, -122.3316, "Outdoor"),
    "SF":  (37.4033, -121.9694, "Outdoor"),
    "TB":  (27.9759, -82.5033, "Outdoor"),
    "TEN": (36.1665, -86.7713, "Outdoor"),
    "WSH": (38.9076, -76.8645, "Outdoor"),
}

WMO_CONDITIONS: dict[int, tuple[str, str]] = {
    0: ("Clear Sky", "clear"),
    1: ("Mostly Clear", "partly"),
    2: ("Partly Cloudy", "partly"),
    3: ("Overcast", "cloudy"),
    45: ("Fog", "cloudy"),
    48: ("Freezing Fog", "cloudy"),
    51: ("Light Drizzle", "rain"),
    53: ("Drizzle", "rain"),
    55: ("Heavy Drizzle", "rain"),
    61: ("Light Rain", "rain"),
    63: ("Rain", "rain"),
    65: ("Heavy Rain", "rain"),
    66: ("Freezing Rain", "rain"),
    67: ("Heavy Freezing Rain", "rain"),
    71: ("Light Snow", "snow"),
    73: ("Snow", "snow"),
    75: ("Heavy Snow", "snow"),
    77: ("Snow Grains", "snow"),
    80: ("Light Showers", "rain"),
    81: ("Rain Showers", "rain"),
    82: ("Heavy Showers", "rain"),
    85: ("Snow Showers", "snow"),
    86: ("Heavy Snow Showers", "snow"),
    95: ("Thunderstorms", "storm"),
    96: ("Thunderstorms & Hail", "storm"),
    99: ("Severe Thunderstorms", "storm"),
}

STREAMING_MAP: dict[str, str] = {
    "CBS": "Paramount+ (local market)",
    "FOX": "FOX Sports / FOX One (TV/market req.)",
    "NBC": "Peacock",
    "ESPN": "ESPN app (TV provider) / NFL+ (mobile)",
    "ABC": "ESPN app / local ABC",
    "NFL NET": "NFL+ (mobile/TV)",
    "NFL NETWORK": "NFL+ (mobile/TV)",
    "PRIME VIDEO": "Prime Video",
    "NETFLIX": "Netflix",
    "PEACOCK": "Peacock",
}


def format_channels(broadcasts: list[str], state: str, week: int) -> dict:
    clean = []
    seen = set()
    for b in broadcasts:
        nm = b.strip()
        if not nm:
            continue
        up = nm.upper()
        if up == "FOX":
            nm = "FOX"
        if up not in seen:
            seen.add(up)
            clean.append(nm)
    if not clean:
        note = "TBD (flex schedule announced after Week 17)" if week == 18 else "TBD"
        return {"tv": [], "streaming": [], "display": note}
    streaming = []
    for nm in clean:
        st = STREAMING_MAP.get(nm.upper())
        if st and st not in streaming and st.upper() not in seen:
            streaming.append(st)
    disp = " / ".join(clean)
    if streaming:
        disp += " · Stream: " + ", ".join(streaming)
    return {"tv": clean, "streaming": streaming, "display": disp}


def fetch_game_weather(home_abbr: str, date_iso: str, indoor: bool, espn_weather: dict | None) -> dict:
    """Fetch kickoff-hour weather forecast via Open-Meteo + ESPN AccuWeather fallback."""
    lat, lon, roof = STADIUM_COORDS.get(home_abbr, (37.4033, -121.9694, "Indoor" if indoor else "Outdoor"))
    if indoor and roof == "Outdoor":
        roof = "Indoor Dome"

    is_retractable = "retractable" in roof.lower()
    result: dict = {
        "roof": roof,
        "is_indoor": roof != "Outdoor",
        "is_retractable": is_retractable,
        "available": False,
        "temp_f": None,
        "feels_like_f": None,
        "high_f": None,
        "low_f": None,
        "precip_pct": None,
        "wind_mph": None,
        "gust_mph": None,
        "condition": (
            "Retractable Roof (status TBD; est. ~70°F if closed)"
            if is_retractable
            else ("Indoor Dome (est. ~70°F)" if roof != "Outdoor" else "Forecast pending")
        ),
        "icon": "dome" if roof != "Outdoor" else "pending",
        "summary": "",
        "source": "",
    }

    target_date = ""
    target_hour = ""
    if date_iso:
        try:
            dt_utc = datetime.fromisoformat(date_iso.replace("Z", "+00:00"))
            target_date = dt_utc.strftime("%Y-%m-%d")
            target_hour = dt_utc.strftime("%Y-%m-%dT%H:00")
        except Exception:
            pass

    # 1. Try Open-Meteo 16-day hourly & daily forecast
    if target_date:
        try:
            url = (
                f"https://api.open-meteo.com/v1/forecast?latitude={lat}&longitude={lon}"
                "&hourly=temperature_2m,apparent_temperature,precipitation_probability,weather_code,wind_speed_10m,wind_gusts_10m"
                "&daily=temperature_2m_max,temperature_2m_min,precipitation_probability_max,weather_code,wind_speed_10m_max"
                "&temperature_unit=fahrenheit&wind_speed_unit=mph&timezone=UTC&forecast_days=16"
            )
            om = fetch_json(url, retries=2, timeout=10)
            h_times = (om.get("hourly") or {}).get("time") or []
            d_times = (om.get("daily") or {}).get("time") or []

            # Daily high/low
            d_idx = d_times.index(target_date) if target_date in d_times else -1
            if d_idx >= 0:
                hi = om["daily"]["temperature_2m_max"][d_idx]
                lo = om["daily"]["temperature_2m_min"][d_idx]
                if hi is not None:
                    result["high_f"] = round(float(hi))
                if lo is not None:
                    result["low_f"] = round(float(lo))

            # Exact kickoff hour (if kickoff time is known, not 05:00Z TBD placeholder)
            is_tbd_time = target_hour.endswith("T05:00")
            if not is_tbd_time and target_hour in h_times:
                hi_idx = h_times.index(target_hour)
                h = om["hourly"]
                t_val = h["temperature_2m"][hi_idx]
                if t_val is not None:
                    result["available"] = True
                    result["temp_f"] = round(float(t_val))
                    fl = h["apparent_temperature"][hi_idx]
                    pp = h["precipitation_probability"][hi_idx]
                    ws = h["wind_speed_10m"][hi_idx]
                    wg = h["wind_gusts_10m"][hi_idx]
                    wmo = h["weather_code"][hi_idx]
                    if fl is not None:
                        result["feels_like_f"] = round(float(fl))
                    if pp is not None:
                        result["precip_pct"] = int(round(float(pp)))
                    if ws is not None:
                        result["wind_mph"] = round(float(ws))
                    if wg is not None:
                        result["gust_mph"] = round(float(wg))
                    if wmo is not None:
                        cond, icon = WMO_CONDITIONS.get(int(wmo), ("Fair", "partly"))
                        result["condition"] = cond
                        result["icon"] = icon
                    result["source"] = "Open-Meteo (kickoff hour)"
            elif d_idx >= 0 and result["high_f"] is not None:
                d = om["daily"]
                result["available"] = True
                result["temp_f"] = result["high_f"]
                pp = d["precipitation_probability_max"][d_idx]
                ws = d["wind_speed_10m_max"][d_idx]
                wmo = d["weather_code"][d_idx]
                if pp is not None:
                    result["precip_pct"] = int(round(float(pp)))
                if ws is not None:
                    result["wind_mph"] = round(float(ws))
                if wmo is not None:
                    cond, icon = WMO_CONDITIONS.get(int(wmo), ("Fair", "partly"))
                    result["condition"] = cond
                    result["icon"] = icon
                result["source"] = "Open-Meteo (game-day outlook)"
        except Exception as exc:
            print(f"Warning: Open-Meteo fetch failed for {home_abbr}: {exc}", file=sys.stderr)

    # 2. Blend / fallback with ESPN AccuWeather if available
    if espn_weather and isinstance(espn_weather, dict):
        et = espn_weather.get("temperature")
        ep = espn_weather.get("precipitation")
        eg = espn_weather.get("gust")
        if not result["available"] and et is not None:
            result["available"] = True
            result["temp_f"] = int(round(float(et)))
            if ep is not None:
                result["precip_pct"] = int(round(float(ep)))
            if eg is not None:
                result["gust_mph"] = int(round(float(eg)))
            result["source"] = "ESPN / AccuWeather"
        elif result["available"] and ep is not None and result["precip_pct"] is not None:
            # Surface ESPN AccuWeather precip if higher/notable alongside Open-Meteo
            result["espn_temp_f"] = int(round(float(et))) if et is not None else None
            result["espn_precip_pct"] = int(round(float(ep)))
            result["source"] = "Open-Meteo + AccuWeather"

    # Reconcile clear-sky WMO label if precip probability is elevated
    if not result["is_indoor"] and result["available"]:
        max_p = max(result["precip_pct"] or 0, result.get("espn_precip_pct") or 0)
        if result["condition"] in ("Clear Sky", "Mostly Clear") and max_p >= 35:
            result["condition"] = "Chance of Showers"
            result["icon"] = "rain"
        if result.get("espn_precip_pct") is not None and result["precip_pct"] is not None:
            result["precip_pct"] = max(result["precip_pct"], result["espn_precip_pct"])

    # Build clean human-readable summary string
    if result["is_indoor"]:
        indoor_note = "roof status TBD; est. ~70°F if closed" if result.get("is_retractable") else "est. ~70°F inside"
        if result["available"] and result["temp_f"] is not None:
            result["summary"] = (
                f"{roof} ({indoor_note}) · Outside: {result['temp_f']}°F {result['condition']}"
                + (f", {result['precip_pct']}% precip" if result["precip_pct"] is not None else "")
            )
        else:
            result["summary"] = f"{roof} ({indoor_note})"
    elif result["available"] and result["temp_f"] is not None:
        parts = [f"{result['temp_f']}°F {result['condition']}"]
        if result["feels_like_f"] is not None and abs(result["feels_like_f"] - result["temp_f"]) >= 3:
            parts.append(f"Feels like {result['feels_like_f']}°F")
        if result["precip_pct"] is not None:
            parts.append(f"{result['precip_pct']}% precip")
        if result["wind_mph"] is not None:
            w_txt = f"Wind {result['wind_mph']} mph"
            if result["gust_mph"] and result["gust_mph"] >= result["wind_mph"] + 5:
                w_txt += f" (gusts {result['gust_mph']})"
            parts.append(w_txt)
        result["summary"] = " · ".join(parts)
    else:
        result["summary"] = f"{roof} · Detailed forecast available closer to game day"

    return result


def fetch_bytes(url: str, retries: int = 2, timeout: int = 15) -> bytes:
    last_err: Exception | None = None
    for attempt in range(1, retries + 1):
        try:
            req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT})
            with urllib.request.urlopen(req, timeout=timeout) as resp:
                return resp.read()
        except Exception as exc:
            last_err = exc
            if attempt < retries:
                time.sleep(0.8 * attempt)
    raise RuntimeError(f"Failed to fetch {url}: {last_err}")


def fetch_json(url: str, retries: int = 2, timeout: int = 15) -> dict:
    return json.loads(fetch_bytes(url, retries=retries, timeout=timeout).decode("utf-8", "replace"))


def american_to_prob(odds_str: str | int | float | None) -> float | None:
    if odds_str is None:
        return None
    s = str(odds_str).strip().upper()
    if not s or s in ("OFF", "EVEN", "-", "N/A"):
        return 0.5 if s == "EVEN" else None
    try:
        val = float(s)
    except ValueError:
        return None
    if val == 0:
        return None
    if val < 0:
        return (-val) / (-val + 100.0)
    return 100.0 / (val + 100.0)


def prob_to_american(p: float) -> str:
    p = max(0.01, min(0.99, p))
    if p >= 0.5:
        val = -round((p / (1.0 - p)) * 100 / 5) * 5
        return str(int(val))
    val = round(((1.0 - p) / p) * 100 / 5) * 5
    return f"+{int(val)}"


def no_vig_probs(away_ml: str | None, home_ml: str | None) -> tuple[float | None, float | None]:
    pa = american_to_prob(away_ml)
    ph = american_to_prob(home_ml)
    if pa is None or ph is None or (pa + ph) <= 0:
        return None, None
    tot = pa + ph
    return pa / tot, ph / tot


def margin_to_win_prob(margin_home: float) -> float:
    """Convert expected home point margin (positive = home favored) to home win probability."""
    x = max(-35.0, min(35.0, margin_home * SPREAD_K))
    return 1.0 / (1.0 + math.exp(-x))


def round_half(val: float) -> float:
    """Round half up to nearest 0.5 (matches JS Math.round exactly, avoiding Python banker's rounding)."""
    return math.floor(val * 2.0 + 0.5) / 2.0


def fmt_spread(fav_abbr: str, fav_margin: float) -> str:
    sp = round_half(abs(fav_margin))
    if sp < 0.5:
        return "PK"
    sp_str = f"{sp:.1f}" if sp % 1 else f"{int(sp)}"
    return f"{fav_abbr} -{sp_str}"


def ensure_team_logos(source_dir: Path, team_abbrs: list[str]) -> dict:
    """Fetch and cache official 49ers hero SVG + compact 48x48 PNG logos for all 32 NFL teams."""
    cache_path = source_dir / "team_logos.json"
    cache = json.loads(cache_path.read_text(encoding="utf-8")) if cache_path.is_file() else {}
    changed = False

    if not cache.get("sf_hero_svg"):
        try:
            svg_bytes = fetch_bytes("https://static.www.nfl.com/t_q-best/league/api/clubs/logos/SF")
            cache["sf_hero_svg"] = "data:image/svg+xml;base64," + base64.b64encode(svg_bytes).decode("ascii")
            changed = True
        except Exception as exc:
            print(f"Warning: could not fetch SF hero SVG: {exc}", file=sys.stderr)

    teams_map: dict[str, str] = cache.setdefault("teams", {})
    missing = [a for a in team_abbrs if a and a not in teams_map]
    if missing:
        def get_logo(abbr: str) -> tuple[str, str]:
            espn_code = abbr.lower()
            url = f"https://a.espncdn.com/combiner/i?img=/i/teamlogos/nfl/500/{espn_code}.png&h=48&w=48"
            try:
                png = fetch_bytes(url, retries=2, timeout=10)
                return abbr, "data:image/png;base64," + base64.b64encode(png).decode("ascii")
            except Exception:
                return abbr, ""

        with ThreadPoolExecutor(max_workers=8) as ex:
            for abbr, uri in ex.map(get_logo, missing):
                if uri:
                    teams_map[abbr] = uri
                    changed = True

    if changed:
        cache_path.write_text(json.dumps(cache, indent=2) + "\n", encoding="utf-8")
    return cache


def parse_record_pair(rec_str: str) -> tuple[int, int, int]:
    parts = [p for p in str(rec_str or "0-0").split("-") if p.isdigit()]
    if len(parts) >= 3:
        return int(parts[0]), int(parts[1]), int(parts[2])
    if len(parts) == 2:
        return int(parts[0]), int(parts[1]), 0
    return 0, 0, 0


def win_pct(w: int, l: int, t: int) -> float:
    g = w + l + t
    return (w + 0.5 * t) / g if g > 0 else 0.5


def fetch_standings_and_fpi() -> tuple[dict[str, dict], dict[str, str]]:
    """Fetch 32-team live standings (by conf & div) and ESPN FPI ratings."""
    st_json = fetch_json(
        f"https://site.api.espn.com/apis/v2/sports/football/nfl/standings?season={SEASON_YEAR}&level=3"
    )
    teams_by_abbr: dict[str, dict] = {}
    id_to_abbr: dict[str, str] = {}

    for conf in st_json.get("children", []):
        conf_abbr = conf.get("abbreviation", "")
        for div in conf.get("children", []):
            div_name = div.get("name", "")
            for entry in div.get("standings", {}).get("entries", []):
                t = entry.get("team", {})
                tid = str(t.get("id", ""))
                abbr = t.get("abbreviation", "")
                if not abbr:
                    continue
                id_to_abbr[tid] = abbr
                stats_val: dict[str, float] = {}
                stats_disp: dict[str, str] = {}
                clincher_desc = ""
                for s in entry.get("stats", []):
                    nm = s.get("name", "")
                    if "value" in s and s["value"] is not None:
                        try:
                            stats_val[nm] = float(s["value"])
                        except (TypeError, ValueError):
                            pass
                    stats_disp[nm] = str(s.get("displayValue", ""))
                    if nm == "clincher":
                        clincher_desc = str(s.get("description", ""))

                w = int(stats_val.get("wins", 0))
                l = int(stats_val.get("losses", 0))
                ties = int(stats_val.get("ties", 0))
                gp = max(1, w + l + ties)
                pf = float(stats_val.get("pointsFor", 0))
                pa = float(stats_val.get("pointsAgainst", 0))
                dw, dl, dt = parse_record_pair(stats_disp.get("vs. Div.", "0-0"))
                cw, cl, ct = parse_record_pair(stats_disp.get("vs. Conf.", "0-0"))

                teams_by_abbr[abbr] = {
                    "id": tid,
                    "abbr": abbr,
                    "name": t.get("displayName", abbr),
                    "short_name": t.get("shortDisplayName") or t.get("name") or abbr,
                    "conference": conf_abbr,
                    "division": div_name,
                    "current_seed": int(stats_val.get("playoffSeed", 16)),
                    "wins": w,
                    "losses": l,
                    "ties": ties,
                    "record": stats_disp.get("overall") or f"{w}-{l}" + (f"-{ties}" if ties else ""),
                    "win_pct": round(win_pct(w, l, ties), 4),
                    "conf_record": stats_disp.get("vs. Conf.", ""),
                    "div_record": stats_disp.get("vs. Div.", ""),
                    "home_record": stats_disp.get("Home", ""),
                    "road_record": stats_disp.get("Road", ""),
                    "div_w": dw,
                    "div_l": dl,
                    "div_t": dt,
                    "conf_w": cw,
                    "conf_l": cl,
                    "conf_t": ct,
                    "pf": int(pf),
                    "pa": int(pa),
                    "ppg": round(pf / gp, 1),
                    "papg": round(pa / gp, 1),
                    "pt_diff": int(pf - pa),
                    "streak": stats_disp.get("streak", ""),
                    "clincher": stats_disp.get("clincher", ""),
                    "clincher_desc": clincher_desc,
                    # FPI defaults (populated below)
                    "fpi": 0.0,
                    "fpi_rank": 16,
                    "off_eff": 50.0,
                    "off_eff_rank": 16,
                    "def_eff": 50.0,
                    "def_eff_rank": 16,
                    "epa_off": 0.0,
                    "epa_def": 0.0,
                    "fpi_proj_w": float(w),
                    "fpi_proj_l": float(l),
                    "fpi_make_playoffs": 0.0,
                    "fpi_win_div": 0.0,
                    "fpi_make_div": 0.0,
                    "fpi_make_conf": 0.0,
                    "fpi_make_sb": 0.0,
                    "fpi_win_sb": 0.0,
                    "sos_rem_rank": 16,
                }

    # Fetch ESPN FPI powerindex for all 32 teams
    try:
        pi_json = fetch_json(
            f"https://sports.core.api.espn.com/v2/sports/football/leagues/nfl/seasons/{SEASON_YEAR}/powerindex?limit=32"
        )
        for item in pi_json.get("items", []):
            ref = item.get("team", {}).get("$ref", "")
            m = re.search(r"/teams/(\d+)", ref)
            if not m:
                continue
            abbr = id_to_abbr.get(m.group(1))
            if not abbr or abbr not in teams_by_abbr:
                continue
            t = teams_by_abbr[abbr]
            p_map = {s.get("name"): s.get("value") for s in item.get("predictives", []) if s.get("value") is not None}
            e_map = {s.get("name"): s.get("value") for s in item.get("efficiencies", []) if s.get("value") is not None}
            t["fpi"] = round(float(p_map.get("fpi", 0.0)), 1)
            t["fpi_rank"] = int(float(p_map.get("fpirank", 16)))
            t["epa_off"] = round(float(p_map.get("epaoffense", 0.0)), 2)
            t["epa_def"] = round(float(p_map.get("epadefense", 0.0)), 2)
            t["fpi_proj_w"] = round(float(p_map.get("projectedw", t["wins"])), 1)
            t["fpi_proj_l"] = round(float(p_map.get("projectedl", t["losses"])), 1)
            t["fpi_make_playoffs"] = round(float(p_map.get("probmakeplayoffs", 0.0)), 1)
            t["fpi_win_div"] = round(float(p_map.get("probwindiv", 0.0)), 1)
            t["fpi_make_div"] = round(float(p_map.get("probmakedivplayoffs", 0.0)), 1)
            t["fpi_make_conf"] = round(float(p_map.get("probmakeconfchamp", 0.0)), 1)
            t["fpi_make_sb"] = round(float(p_map.get("probmaketitlegame", 0.0)), 1)
            t["fpi_win_sb"] = round(float(p_map.get("probwintitle", 0.0)), 1)
            t["sos_rem_rank"] = int(float(p_map.get("sosremainingrank", 16)))
            t["off_eff"] = round(float(e_map.get("offefficiency", 50.0)), 1)
            t["off_eff_rank"] = int(float(e_map.get("offefficiencyrank", 16)))
            t["def_eff"] = round(float(e_map.get("defefficiency", 50.0)), 1)
            t["def_eff_rank"] = int(float(e_map.get("defefficiencyrank", 16)))
    except Exception as exc:
        print(f"Warning: ESPN FPI fetch failed: {exc}", file=sys.stderr)

    return teams_by_abbr, id_to_abbr


def fetch_full_season_games(teams: dict[str, dict]) -> tuple[int, list[dict]]:
    """Fetch all 18 regular-season weeks concurrently + current week number."""
    cur_sb = fetch_json("https://site.api.espn.com/apis/site/v2/sports/football/nfl/scoreboard")
    current_week = int(cur_sb.get("week", {}).get("number", 16))

    def get_week(w: int) -> tuple[int, dict]:
        return w, fetch_json(
            f"https://site.api.espn.com/apis/site/v2/sports/football/nfl/scoreboard?seasontype=2&week={w}&dates={SEASON_YEAR}"
        )

    with ThreadPoolExecutor(max_workers=8) as ex:
        week_data = dict(ex.map(get_week, range(1, 19)))

    games: list[dict] = []
    for w in range(1, 19):
        sb = week_data.get(w, {})
        for ev in sb.get("events", []):
            comp = (ev.get("competitions") or [{}])[0]
            competitors = comp.get("competitors") or []
            home = next((c for c in competitors if c.get("homeAway") == "home"), None)
            away = next((c for c in competitors if c.get("homeAway") == "away"), None)
            if not home or not away:
                continue
            h_abbr = home.get("team", {}).get("abbreviation", "")
            a_abbr = away.get("team", {}).get("abbreviation", "")
            if h_abbr not in teams or a_abbr not in teams:
                continue

            st_type = comp.get("status", {}).get("type", {})
            state = st_type.get("state", "pre")  # pre, in, post
            completed = bool(st_type.get("completed", False))
            status_detail = st_type.get("shortDetail", "")
            period = int(comp.get("status", {}).get("period", 0) or 0)
            clock = comp.get("status", {}).get("displayClock", "")

            h_score = int(home.get("score") or 0) if state != "pre" else None
            a_score = int(away.get("score") or 0) if state != "pre" else None

            # Parse kickoff in Pacific Time
            date_iso = ev.get("date", "")
            kickoff_pt = status_detail
            if date_iso and state == "pre" and "TBD" not in status_detail.upper():
                try:
                    dt_utc = datetime.fromisoformat(date_iso.replace("Z", "+00:00"))
                    dt_pt = dt_utc.astimezone(PT)
                    kickoff_pt = dt_pt.strftime("%a %b %d · %I:%M %p %Z").replace(" 0", " ")
                except Exception:
                    pass

            # Extract DraftKings betting odds if available
            odds_list = comp.get("odds") or []
            od = odds_list[0] if odds_list else {}
            provider = od.get("provider", {}).get("displayName", "DraftKings") if od else ""
            spread_details = od.get("details", "")
            home_spread = od.get("spread")  # ESPN convention: negative means home favored
            over_under = od.get("overUnder")
            ml_obj = od.get("moneyline") or {}
            home_ml = (ml_obj.get("home", {}).get("close", {}) or {}).get("odds", "")
            away_ml = (ml_obj.get("away", {}).get("close", {}) or {}).get("odds", "")
            ps_obj = od.get("pointSpread") or {}
            home_spread_open = (ps_obj.get("home", {}).get("open", {}) or {}).get("line", "")
            home_spread_odds = (ps_obj.get("home", {}).get("close", {}) or {}).get("odds", "")
            away_spread_odds = (ps_obj.get("away", {}).get("close", {}) or {}).get("odds", "")
            tot_obj = od.get("total") or {}
            ou_open = (tot_obj.get("over", {}).get("open", {}) or {}).get("line", "").lstrip("oO")
            over_odds = (tot_obj.get("over", {}).get("close", {}) or {}).get("odds", "")
            under_odds = (tot_obj.get("under", {}).get("close", {}) or {}).get("odds", "")

            # Compute market/model home win probability
            fpi_margin_home = (teams[h_abbr]["fpi"] - teams[a_abbr]["fpi"]) + HOME_FIELD_PTS
            away_imp, home_imp = no_vig_probs(away_ml, home_ml)

            if state == "post" or completed:
                if h_score is not None and a_score is not None:
                    if h_score > a_score:
                        home_win_prob = 1.0
                    elif a_score > h_score:
                        home_win_prob = 0.0
                    else:
                        home_win_prob = 0.5
                else:
                    home_win_prob = 0.5
            elif state == "in":
                # Live in-progress probability from current margin + remaining game fraction
                score_margin = (h_score or 0) - (a_score or 0)
                mins_left = max(0.5, (4 - min(4, period)) * 15.0 + (7.5 if period <= 4 else 2.0))
                try:
                    if ":" in clock:
                        mm, ss = clock.split(":")
                        mins_left = max(0.25, (4 - min(4, period)) * 15.0 + int(mm) + int(ss) / 60.0)
                except Exception:
                    pass
                frac = min(1.0, mins_left / 60.0)
                eff_margin = score_margin + fpi_margin_home * frac
                eff_k = SPREAD_K / max(0.22, math.sqrt(frac))
                home_win_prob = 1.0 / (1.0 + math.exp(-max(-20.0, min(20.0, eff_margin * eff_k))))
            elif home_imp is not None:
                home_win_prob = home_imp
            elif home_spread is not None:
                try:
                    home_win_prob = margin_to_win_prob(-float(home_spread))
                except (TypeError, ValueError):
                    home_win_prob = margin_to_win_prob(fpi_margin_home)
            else:
                home_win_prob = margin_to_win_prob(fpi_margin_home)

            # Projected / implied team totals
            if over_under is not None and home_spread is not None:
                try:
                    ou_val = float(over_under)
                    h_sp = float(home_spread)
                    proj_home = round((ou_val - h_sp) / 2.0, 1)
                    proj_away = round((ou_val + h_sp) / 2.0, 1)
                except (TypeError, ValueError):
                    ou_val = None
                    proj_home = proj_away = None
            else:
                ou_val = None
                est_tot = round_half(
                    max(
                        38.0,
                        min(
                            55.0,
                            (teams[h_abbr]["ppg"] + teams[a_abbr]["papg"] + teams[a_abbr]["ppg"] + teams[h_abbr]["papg"])
                            / 2.0,
                        ),
                    )
                )
                proj_home = round((est_tot + fpi_margin_home) / 2.0, 1)
                proj_away = round((est_tot - fpi_margin_home) / 2.0, 1)

            broadcasts: list[str] = []
            for b in (comp.get("broadcasts") or []):
                for nm in (b.get("names") or []):
                    if nm and nm not in broadcasts:
                        broadcasts.append(nm)
            if not broadcasts:
                for gb in (comp.get("geoBroadcasts") or []):
                    sn = ((gb.get("media") or {}).get("shortName") or "").strip()
                    if sn and sn not in broadcasts:
                        broadcasts.append(sn)
            venue_obj = comp.get("venue") or {}
            v_addr = venue_obj.get("address") or {}
            venue_name = venue_obj.get("fullName", "")
            venue_city = v_addr.get("city", "")
            venue_state = v_addr.get("state", "")
            venue_indoor = bool(venue_obj.get("indoor", False))
            venue_loc = ", ".join(x for x in (venue_city, venue_state) if x)
            channels_info = format_channels(broadcasts, state, w)

            games.append(
                {
                    "id": str(ev.get("id", "")),
                    "week": w,
                    "short_name": ev.get("shortName", f"{a_abbr} @ {h_abbr}"),
                    "date": date_iso,
                    "kickoff_pt": kickoff_pt,
                    "broadcast": broadcasts[0] if broadcasts else "",
                    "channels": channels_info,
                    "venue": {
                        "name": venue_name,
                        "city": venue_city,
                        "state": venue_state,
                        "location": venue_loc,
                        "indoor": venue_indoor,
                        "roof": STADIUM_COORDS.get(h_abbr, (0, 0, "Indoor" if venue_indoor else "Outdoor"))[2],
                    },
                    "state": state,
                    "completed": completed,
                    "status_detail": status_detail,
                    "away": a_abbr,
                    "home": h_abbr,
                    "away_score": a_score,
                    "home_score": h_score,
                    "provider": provider,
                    "spread_details": spread_details,
                    "home_spread": float(home_spread) if home_spread is not None else None,
                    "home_spread_open": home_spread_open,
                    "home_spread_odds": home_spread_odds,
                    "away_spread_odds": away_spread_odds,
                    "over_under": ou_val,
                    "ou_open": ou_open,
                    "over_odds": over_odds,
                    "under_odds": under_odds,
                    "away_ml": away_ml,
                    "home_ml": home_ml,
                    "market_away_prob": round(away_imp * 100, 1) if away_imp is not None else None,
                    "market_home_prob": round(home_imp * 100, 1) if home_imp is not None else None,
                    "model_home_prob": round(home_win_prob * 100, 1),
                    "model_away_prob": round((1.0 - home_win_prob) * 100, 1),
                    "espn_away_prob": None,
                    "espn_home_prob": None,
                    "proj_away_pts": proj_away,
                    "proj_home_pts": proj_home,
                    "fpi_spread_str": fmt_spread(h_abbr if fpi_margin_home >= 0 else a_abbr, fpi_margin_home),
                    "weather": None,
                    "_sim_home_prob": home_win_prob,
                }
            )

    # Enrich ONLY remaining 49ers games with ESPN Matchup Predictor + Live Weather Forecast
    sf_targets = [g for g in games if ("SF" in (g["away"], g["home"])) and not g["completed"]]

    def enrich_sf_game(g: dict) -> tuple[str, float | None, float | None, dict]:
        ap = hp = None
        espn_wx = None
        try:
            s = fetch_json(
                f"https://site.api.espn.com/apis/site/v2/sports/football/nfl/summary?event={g['id']}",
                retries=1,
                timeout=10,
            )
            pr = s.get("predictor") or {}
            hp_raw = pr.get("homeTeam", {}).get("gameProjection")
            ap_raw = pr.get("awayTeam", {}).get("gameProjection")
            if ap_raw:
                ap = float(ap_raw)
            if hp_raw:
                hp = float(hp_raw)
            espn_wx = (s.get("gameInfo") or {}).get("weather")
        except Exception:
            pass
        wx = fetch_game_weather(g["home"], g["date"], g["venue"]["indoor"], espn_wx)
        return g["id"], ap, hp, wx

    if sf_targets:
        with ThreadPoolExecutor(max_workers=4) as ex:
            sf_map = {gid: (ap, hp, wx) for gid, ap, hp, wx in ex.map(enrich_sf_game, sf_targets)}
        for g in sf_targets:
            ap, hp, wx = sf_map.get(g["id"], (None, None, None))
            if ap is not None and hp is not None:
                g["espn_away_prob"] = round(ap, 1)
                g["espn_home_prob"] = round(hp, 1)
            g["weather"] = wx

    return current_week, games


def fetch_futures(teams: dict[str, dict], id_to_abbr: dict[str, str]) -> dict:
    """Fetch live DraftKings futures (Super Bowl, Conf, Divisions, Playoffs, Awards)."""
    out: dict = {
        "provider": "DraftKings",
        "super_bowl": [],
        "nfc": [],
        "afc": [],
        "divisions": {},
        "make_playoffs": [],
        "awards": [],
    }
    try:
        fut = fetch_json(
            f"https://sports.core.api.espn.com/v2/sports/football/leagues/nfl/seasons/{SEASON_YEAR}/futures?limit=50"
        )
    except Exception as exc:
        print(f"Warning: ESPN futures fetch failed: {exc}", file=sys.stderr)
        return out

    athlete_refs: set[str] = set()
    raw_awards: list[tuple[str, list[dict]]] = []

    def parse_team_books(books: list[dict]) -> list[dict]:
        rows = []
        for b in books:
            ref = b.get("team", {}).get("$ref", "")
            m = re.search(r"/teams/(\d+)", ref)
            if not m:
                continue
            abbr = id_to_abbr.get(m.group(1))
            if not abbr or abbr not in teams:
                continue
            odds_str = str(b.get("value", ""))
            imp = american_to_prob(odds_str)
            rows.append(
                {
                    "abbr": abbr,
                    "name": teams[abbr]["name"],
                    "conference": teams[abbr]["conference"],
                    "record": teams[abbr]["record"],
                    "odds": odds_str,
                    "implied_prob": round(imp * 100, 1) if imp is not None else None,
                    "fpi_sb_prob": teams[abbr]["fpi_win_sb"],
                    "fpi_conf_prob": teams[abbr]["fpi_make_sb"],
                }
            )
        # Normalize implied probabilities (remove vig) for multi-way markets
        raw_sum = sum((r["implied_prob"] or 0.0) for r in rows)
        if raw_sum > 0:
            for r in rows:
                if r["implied_prob"] is not None:
                    r["fair_prob"] = round((r["implied_prob"] / raw_sum) * 100.0, 1)
                else:
                    r["fair_prob"] = None
        return rows

    for item in fut.get("items", []):
        fid = int(item.get("id", 0) or 0)
        name = item.get("name", "")
        f0 = (item.get("futures") or [{}])[0]
        books = f0.get("books") or []
        if not books:
            continue

        if fid == 1561 or "Super Bowl" in name:
            out["super_bowl"] = parse_team_books(books)
        elif fid == 3904 or "(N) Conference" in name:
            out["nfc"] = parse_team_books(books)
        elif fid == 2757 or "(A) Conference" in name:
            out["afc"] = parse_team_books(books)

    return out


def _tiebreak_sort_key(
    abbr: str,
    tied_group: list[str],
    w_map: dict[str, int],
    l_map: dict[str, int],
    t_map: dict[str, int],
    div_w: dict[str, int],
    div_l: dict[str, int],
    div_t: dict[str, int],
    conf_w: dict[str, int],
    conf_l: dict[str, int],
    conf_t: dict[str, int],
    h2h: dict[tuple[str, str], list[int]],
    beaten_opps: dict[str, list[str]],
    teams: dict[str, dict],
    same_div: bool,
    common_opps_map: dict[tuple[str, str], set[str]] | None = None,
) -> tuple:
    # 1. Head-to-head among tied group (for 2-team ties, or complete sweep in 3+ ties)
    h2h_score = 0.5
    if len(tied_group) == 2:
        other = tied_group[1] if tied_group[0] == abbr else tied_group[0]
        rec = h2h.get((abbr, other))
        if rec and (rec[0] + rec[1] + rec[2]) > 0:
            h2h_score = win_pct(rec[0], rec[1], rec[2])
    elif len(tied_group) > 2:
        hw = hl = ht = 0
        played_all = True
        for other in tied_group:
            if other == abbr:
                continue
            rec = h2h.get((abbr, other))
            if not rec or (rec[0] + rec[1] + rec[2]) == 0:
                played_all = False
            else:
                hw += rec[0]
                hl += rec[1]
                ht += rec[2]
        if played_all and (hw + hl + ht) > 0:
            h2h_score = win_pct(hw, hl, ht)

    # 2. Division win % (only for division tiebreak)
    div_pct = win_pct(div_w[abbr], div_l[abbr], div_t[abbr]) if same_div else 0.0

    # 3. Conference win %
    conf_pct = win_pct(conf_w[abbr], conf_l[abbr], conf_t[abbr])

    # 4. Common games win % (for 2-team conference tie with >= 4 common opponents)
    common_pct = 0.5
    if not same_div and len(tied_group) == 2 and common_opps_map:
        other = tied_group[1] if tied_group[0] == abbr else tied_group[0]
        pair_key = (abbr, other) if abbr < other else (other, abbr)
        comm = common_opps_map.get(pair_key)
        if comm and len(comm) >= 4:
            cw_c = cl_c = ct_c = 0
            for o in comm:
                rec = h2h.get((abbr, o))
                if rec:
                    cw_c += rec[0]
                    cl_c += rec[1]
                    ct_c += rec[2]
            if (cw_c + cl_c + ct_c) >= 4:
                common_pct = win_pct(cw_c, cl_c, ct_c)

    # 5. Strength of Victory (SOV)
    b_opps = beaten_opps.get(abbr, [])
    if b_opps:
        sov = sum(win_pct(w_map[o], l_map[o], t_map[o]) for o in b_opps) / len(b_opps)
    else:
        sov = 0.5

    # 6. Point differential + FPI fallback
    return (h2h_score, div_pct, conf_pct, common_pct, sov, teams[abbr]["pt_diff"], teams[abbr]["fpi"])


def rank_teams_nfl(
    abbrs: list[str],
    w_map: dict[str, int],
    l_map: dict[str, int],
    t_map: dict[str, int],
    div_w: dict[str, int],
    div_l: dict[str, int],
    div_t: dict[str, int],
    conf_w: dict[str, int],
    conf_l: dict[str, int],
    conf_t: dict[str, int],
    h2h: dict[tuple[str, str], list[int]],
    beaten_opps: dict[str, list[str]],
    teams: dict[str, dict],
    same_div: bool,
    common_opps_map: dict[tuple[str, str], set[str]] | None = None,
) -> list[str]:
    buckets: dict[float, list[str]] = {}
    for a in abbrs:
        wp = round(win_pct(w_map[a], l_map[a], t_map[a]), 6)
        buckets.setdefault(wp, []).append(a)
    ranked: list[str] = []
    for wp in sorted(buckets.keys(), reverse=True):
        grp = buckets[wp]
        if len(grp) == 1:
            ranked.append(grp[0])
        else:
            grp_sorted = sorted(
                grp,
                key=lambda a: _tiebreak_sort_key(
                    a, grp, w_map, l_map, t_map, div_w, div_l, div_t,
                    conf_w, conf_l, conf_t, h2h, beaten_opps, teams, same_div, common_opps_map,
                ),
                reverse=True,
            )
            ranked.extend(grp_sorted)
    return ranked


def simulate_season(teams: dict[str, dict], games: list[dict], trials: int = SIM_TRIALS) -> tuple[dict[str, dict], dict]:
    """Run deterministic 10,000-trial NFL Monte Carlo simulation with real NFL tiebreakers
    (including Common Games >= 4) and conditional SF #1 seed tracking per remaining game."""
    # Precompute full-season opponent sets for common-games tiebreakers
    season_opps: dict[str, set[str]] = {a: set() for a in teams}
    for g in games:
        season_opps[g["away"]].add(g["home"])
        season_opps[g["home"]].add(g["away"])
    common_opps_map: dict[tuple[str, str], set[str]] = {}
    team_list = sorted(teams.keys())
    for i, a in enumerate(team_list):
        for b in team_list[i + 1:]:
            if teams[a]["conference"] == teams[b]["conference"]:
                comm = season_opps[a] & season_opps[b]
                if len(comm) >= 4:
                    common_opps_map[(a, b)] = comm

    base_w = {a: 0 for a in teams}
    base_l = {a: 0 for a in teams}
    base_t = {a: 0 for a in teams}
    base_div_w = {a: 0 for a in teams}
    base_div_l = {a: 0 for a in teams}
    base_div_t = {a: 0 for a in teams}
    base_conf_w = {a: 0 for a in teams}
    base_conf_l = {a: 0 for a in teams}
    base_conf_t = {a: 0 for a in teams}
    base_h2h: dict[tuple[str, str], list[int]] = {}
    base_beaten: dict[str, list[str]] = {a: [] for a in teams}
    remaining: list[dict] = []

    for g in games:
        a, h = g["away"], g["home"]
        same_div = teams[a]["division"] == teams[h]["division"]
        same_conf = teams[a]["conference"] == teams[h]["conference"]
        if g["completed"] or g["state"] == "post":
            hs = g["home_score"] or 0
            as_ = g["away_score"] or 0
            if hs > as_:
                base_w[h] += 1
                base_l[a] += 1
                base_beaten[h].append(a)
                base_h2h.setdefault((h, a), [0, 0, 0])[0] += 1
                base_h2h.setdefault((a, h), [0, 0, 0])[1] += 1
                if same_div:
                    base_div_w[h] += 1
                    base_div_l[a] += 1
                if same_conf:
                    base_conf_w[h] += 1
                    base_conf_l[a] += 1
            elif as_ > hs:
                base_w[a] += 1
                base_l[h] += 1
                base_beaten[a].append(h)
                base_h2h.setdefault((a, h), [0, 0, 0])[0] += 1
                base_h2h.setdefault((h, a), [0, 0, 0])[1] += 1
                if same_div:
                    base_div_w[a] += 1
                    base_div_l[h] += 1
                if same_conf:
                    base_conf_w[a] += 1
                    base_conf_l[h] += 1
            else:
                base_t[h] += 1
                base_t[a] += 1
                base_h2h.setdefault((h, a), [0, 0, 0])[2] += 1
                base_h2h.setdefault((a, h), [0, 0, 0])[2] += 1
                if same_div:
                    base_div_t[h] += 1
                    base_div_t[a] += 1
                if same_conf:
                    base_conf_t[h] += 1
                    base_conf_t[a] += 1
        else:
            remaining.append(
                {
                    "id": g["id"],
                    "week": g["week"],
                    "a": a,
                    "h": h,
                    "p_h": float(g["_sim_home_prob"]),
                    "same_div": same_div,
                    "same_conf": same_conf,
                }
            )

    confs: dict[str, dict[str, list[str]]] = {"NFC": {}, "AFC": {}}
    for abbr, t in teams.items():
        confs.setdefault(t["conference"], {}).setdefault(t["division"], []).append(abbr)

    seed_src = json.dumps(
        {"w": base_w, "rem": [(r["a"], r["h"], round(r["p_h"], 3)) for r in remaining]},
        sort_keys=True,
    )
    rng = random.Random(int(hashlib.sha256(seed_src.encode()).hexdigest()[:12], 16))

    seed_counts = {a: [0] * 8 for a in teams}
    div_win_counts = {a: 0 for a in teams}
    sum_wins = {a: 0.0 for a in teams}
    sum_losses = {a: 0.0 for a in teams}

    # Conditional SF #1 seed counters per remaining game: [home_won_cnt, home_won_sf1, away_won_cnt, away_won_sf1]
    cond_game = {r["id"]: [0, 0, 0, 0] for r in remaining}
    # Track pair combos for Week 16 (SF game + DET game if both unplayed)
    w16_sf_id = next((r["id"] for r in remaining if r["week"] == 16 and "SF" in (r["a"], r["h"])), None)
    w16_det_id = next((r["id"] for r in remaining if r["week"] == 16 and "DET" in (r["a"], r["h"])), None)
    w16_combos: dict[tuple[bool, bool], list[int]] = {}
    clinch_by_w17_count = 0

    for _ in range(trials):
        w_m = base_w.copy()
        l_m = base_l.copy()
        t_m = base_t.copy()
        dw_m = base_div_w.copy()
        dl_m = base_div_l.copy()
        dt_m = base_div_t.copy()
        cw_m = base_conf_w.copy()
        cl_m = base_conf_l.copy()
        ct_m = base_conf_t.copy()
        h2h = {k: v[:] for k, v in base_h2h.items()}
        beaten = {k: v[:] for k, v in base_beaten.items()}

        trial_home_won: dict[str, bool] = {}
        sf_w_after_17 = base_w["SF"]
        other_nfc_max_after_17: dict[str, int] = {a: base_w[a] for a in teams if teams[a]["conference"] == "NFC" and a != "SF"}

        for r in remaining:
            a, h = r["a"], r["h"]
            home_wins = rng.random() < r["p_h"]
            trial_home_won[r["id"]] = home_wins
            win_t, lose_t = (h, a) if home_wins else (a, h)
            w_m[win_t] += 1
            l_m[lose_t] += 1
            beaten[win_t].append(lose_t)
            h2h.setdefault((win_t, lose_t), [0, 0, 0])[0] += 1
            h2h.setdefault((lose_t, win_t), [0, 0, 0])[1] += 1
            if r["same_div"]:
                dw_m[win_t] += 1
                dl_m[lose_t] += 1
            if r["same_conf"]:
                cw_m[win_t] += 1
                cl_m[lose_t] += 1
            if r["week"] <= 17:
                if win_t == "SF":
                    sf_w_after_17 += 1
                if win_t in other_nfc_max_after_17:
                    other_nfc_max_after_17[win_t] += 1

        # After Week 17, each team has 1 game left in Week 18 -> SF locked #1 outright if sf_w_after_17 > max(other + 1)
        if sf_w_after_17 > max((v + 1 for v in other_nfc_max_after_17.values()), default=0):
            clinch_by_w17_count += 1

        for abbr in teams:
            sum_wins[abbr] += w_m[abbr]
            sum_losses[abbr] += l_m[abbr]

        sf_got_seed1 = False
        for conf_name, div_map in confs.items():
            div_winners: list[str] = []
            div_losers: list[str] = []
            for div_name, d_teams in div_map.items():
                ranked_div = rank_teams_nfl(
                    d_teams, w_m, l_m, t_m, dw_m, dl_m, dt_m, cw_m, cl_m, ct_m,
                    h2h, beaten, teams, same_div=True, common_opps_map=common_opps_map,
                )
                div_winners.append(ranked_div[0])
                div_win_counts[ranked_div[0]] += 1
                div_losers.extend(ranked_div[1:])

            seeds_1_4 = rank_teams_nfl(
                div_winners, w_m, l_m, t_m, dw_m, dl_m, dt_m, cw_m, cl_m, ct_m,
                h2h, beaten, teams, same_div=False, common_opps_map=common_opps_map,
            )
            wild_cards = rank_teams_nfl(
                div_losers, w_m, l_m, t_m, dw_m, dl_m, dt_m, cw_m, cl_m, ct_m,
                h2h, beaten, teams, same_div=False, common_opps_map=common_opps_map,
            )
            if conf_name == "NFC" and seeds_1_4 and seeds_1_4[0] == "SF":
                sf_got_seed1 = True
            ordered = seeds_1_4 + wild_cards
            for idx, abbr in enumerate(ordered):
                bucket = idx if idx < 7 else 7
                seed_counts[abbr][bucket] += 1

        for gid, hw in trial_home_won.items():
            c = cond_game[gid]
            if hw:
                c[0] += 1
                if sf_got_seed1:
                    c[1] += 1
            else:
                c[2] += 1
                if sf_got_seed1:
                    c[3] += 1

        if w16_sf_id and w16_det_id:
            sf_r = next(r for r in remaining if r["id"] == w16_sf_id)
            det_r = next(r for r in remaining if r["id"] == w16_det_id)
            sf_won = trial_home_won[w16_sf_id] if sf_r["h"] == "SF" else (not trial_home_won[w16_sf_id])
            det_won = trial_home_won[w16_det_id] if det_r["h"] == "DET" else (not trial_home_won[w16_det_id])
            cell = w16_combos.setdefault((sf_won, det_won), [0, 0])
            cell[0] += 1
            if sf_got_seed1:
                cell[1] += 1

    sim_out: dict[str, dict] = {}
    for abbr in teams:
        counts = seed_counts[abbr]
        probs = [round(c * 100.0 / trials, 1) for c in counts]
        cl = (teams[abbr].get("clincher") or "").lower()
        clinched_po = cl in ("*", "z", "y", "x")
        clinched_div = cl in ("*", "z", "y")
        clinched_1 = cl == "*"

        make_p = round(sum(counts[:7]) * 100.0 / trials, 1)
        if not clinched_po and make_p >= 100.0:
            make_p = 99.9
        seed1_p = probs[0]
        if not clinched_1 and seed1_p >= 100.0:
            seed1_p = 99.9
            probs[0] = 99.9
        div_p = round(div_win_counts[abbr] * 100.0 / trials, 1)
        if not clinched_div and div_p >= 100.0:
            div_p = 99.9
        best_seed = max(range(7), key=lambda i: counts[i]) + 1 if sum(counts[:7]) > 0 else 8
        sim_out[abbr] = {
            "seed1_prob": seed1_p,
            "win_div_prob": div_p,
            "make_playoffs_prob": make_p,
            "seed_probs": probs[:7],
            "miss_prob": probs[7],
            "most_likely_seed": best_seed,
            "sim_proj_w": round(sum_wins[abbr] / trials, 1),
            "sim_proj_l": round(sum_losses[abbr] / trials, 1),
        }

    cond_probs = {}
    for gid, (hc, hsf1, ac, asf1) in cond_game.items():
        cond_probs[gid] = {
            "sf_seed1_if_home_wins": round(hsf1 * 100.0 / hc, 1) if hc > 0 else None,
            "sf_seed1_if_away_wins": round(asf1 * 100.0 / ac, 1) if ac > 0 else None,
        }
    combo_probs = {}
    for (sfw, detw), (tot, sf1) in w16_combos.items():
        key = f"sf_{'W' if sfw else 'L'}_det_{'W' if detw else 'L'}"
        combo_probs[key] = round(sf1 * 100.0 / tot, 1) if tot > 0 else None

    sim_meta = {
        "cond_game": cond_probs,
        "w16_combos": combo_probs,
        "clinch_by_w17_prob": round(clinch_by_w17_count * 100.0 / trials, 1),
    }
    return sim_out, sim_meta


def predict_playoff_matchup(
    higher_abbr: str,
    lower_abbr: str,
    higher_seed: int,
    lower_seed: int,
    teams: dict[str, dict],
    neutral: bool = False,
) -> dict:
    """Predict winner, win %, spread, over/under, and score for a playoff matchup."""
    th = teams[higher_abbr]
    tl = teams[lower_abbr]
    hfa = 0.0 if neutral else HOME_FIELD_PTS
    margin_h = (th["fpi"] - tl["fpi"]) + hfa
    p_h = margin_to_win_prob(margin_h)
    p_l = 1.0 - p_h

    # Calibrated playoff O/U using both teams' PPG / PAPG + slight playoff defense adjustment (-1.0)
    raw_ou = ((th["ppg"] + tl["papg"]) + (tl["ppg"] + th["papg"])) / 2.0 - 0.8
    ou = round_half(max(38.5, min(55.5, raw_ou)))
    proj_h = max(10, round((ou + margin_h) / 2.0))
    proj_l = max(10, round((ou - margin_h) / 2.0))
    if proj_h == proj_l:
        bump = 1 if abs(margin_h) < 1.5 else 3
        if margin_h >= 0:
            proj_h += bump
        else:
            proj_l += bump

    fav = higher_abbr if margin_h >= 0 else lower_abbr
    winner = higher_abbr if p_h >= 0.5 else lower_abbr
    winner_seed = higher_seed if p_h >= 0.5 else lower_seed

    return {
        "home": higher_abbr,
        "home_seed": higher_seed,
        "away": lower_abbr,
        "away_seed": lower_seed,
        "neutral": neutral,
        "home_win_prob": round(p_h * 100.0, 1),
        "away_win_prob": round(p_l * 100.0, 1),
        "spread": fmt_spread(fav, margin_h),
        "over_under": ou,
        "home_ml": prob_to_american(p_h),
        "away_ml": prob_to_american(p_l),
        "proj_home_score": int(proj_h),
        "proj_away_score": int(proj_l),
        "winner": winner,
        "winner_seed": winner_seed,
    }


def simulate_bracket(nfc_seeds: list[str], afc_seeds: list[str], teams: dict[str, dict]) -> dict:
    """Run full NFL re-seeded bracket (Wild Card -> Divisional -> Conf Champ -> Super Bowl LXI)."""
    def run_conf(seeds: list[str]) -> dict:
        # seeds[0] = #1 .. seeds[6] = #7
        s = {i + 1: seeds[i] for i in range(7)}
        wc_games = [
            predict_playoff_matchup(s[2], s[7], 2, 7, teams),
            predict_playoff_matchup(s[3], s[6], 3, 6, teams),
            predict_playoff_matchup(s[4], s[5], 4, 5, teams),
        ]
        # True NFL re-seeding: #1 plays lowest remaining seed
        wc_winners = sorted([(g["winner_seed"], g["winner"]) for g in wc_games], key=lambda x: x[0])
        lowest_seed, lowest_team = wc_winners[-1]
        mid_hi_seed, mid_hi_team = wc_winners[0]
        mid_lo_seed, mid_lo_team = wc_winners[1]

        div_games = [
            predict_playoff_matchup(s[1], lowest_team, 1, lowest_seed, teams),
            predict_playoff_matchup(mid_hi_team, mid_lo_team, mid_hi_seed, mid_lo_seed, teams),
        ]
        div_winners = sorted([(g["winner_seed"], g["winner"]) for g in div_games], key=lambda x: x[0])
        cc_game = predict_playoff_matchup(
            div_winners[0][1], div_winners[1][1], div_winners[0][0], div_winners[1][0], teams
        )
        return {
            "seeds": [{"seed": i + 1, "abbr": seeds[i]} for i in range(7)],
            "bye": {"seed": 1, "abbr": s[1]},
            "wild_card": wc_games,
            "divisional": div_games,
            "championship": cc_game,
            "champion": cc_game["winner"],
            "champion_seed": cc_game["winner_seed"],
        }

    nfc = run_conf(nfc_seeds)
    afc = run_conf(afc_seeds)
    # Super Bowl LXI (Feb 14, 2027 · SoFi Stadium, Inglewood, CA · Neutral site)
    sb = predict_playoff_matchup(
        nfc["champion"], afc["champion"], nfc["champion_seed"], afc["champion_seed"], teams, neutral=True
    )
    sb["site"] = "SoFi Stadium · Inglewood, CA · Feb 14, 2027"
    sb["title"] = "Super Bowl LXI"
    return {"nfc": nfc, "afc": afc, "super_bowl": sb}


def build_projected_seeds(conf_teams: list[dict]) -> list[str]:
    """Determine projected final 1-7 seeds (4 projected division winners + 3 wild cards)."""
    by_div: dict[str, list[dict]] = {}
    for t in conf_teams:
        by_div.setdefault(t["division"], []).append(t)
    div_winners = []
    others = []
    for div, dlist in by_div.items():
        d_sorted = sorted(
            dlist,
            key=lambda x: (x["win_div_prob"], x["sim_proj_w"], x["fpi"]),
            reverse=True,
        )
        div_winners.append(d_sorted[0])
        others.extend(d_sorted[1:])
    div_winners.sort(key=lambda x: (x["seed1_prob"], x["sim_proj_w"], x["fpi"]), reverse=True)
    others.sort(key=lambda x: (x["make_playoffs_prob"], x["sim_proj_w"], x["fpi"]), reverse=True)
    return [t["abbr"] for t in (div_winners + others[:3])]


def build_seed1_scenarios_and_challengers(
    teams: dict[str, dict],
    games: list[dict],
    current_week: int,
    sim: dict[str, dict],
    sim_meta: dict,
) -> tuple[dict, list[dict]]:
    """Build dynamic week-by-week 49ers #1 seed scenarios, tiebreakers, and challenger games."""
    sf = teams["SF"]
    sf_seed1_prob = sim["SF"]["seed1_prob"]
    sf_rem = [g for g in games if not g["completed"] and "SF" in (g["away"], g["home"])]
    sf_rem.sort(key=lambda x: x["week"])

    # Helper to compute completed H2H, common opponents, and SOV
    def team_games(abbr: str) -> list[dict]:
        return [g for g in games if abbr in (g["away"], g["home"])]

    def season_opps(abbr: str) -> set[str]:
        return {g["away"] if g["home"] == abbr else g["home"] for g in team_games(abbr)}

    def sov_for(abbr: str) -> float:
        beaten = []
        for g in team_games(abbr):
            if g["completed"]:
                won = (g["home"] == abbr and (g["home_score"] or 0) > (g["away_score"] or 0)) or (
                    g["away"] == abbr and (g["away_score"] or 0) > (g["home_score"] or 0)
                )
                if won:
                    beaten.append(g["away"] if g["home"] == abbr else g["home"])
        if not beaten:
            return 0.5
        tw = sum(teams[o]["wins"] for o in beaten)
        tl = sum(teams[o]["losses"] for o in beaten)
        tt = sum(teams[o]["ties"] for o in beaten)
        return round((tw + 0.5 * tt) / max(1, tw + tl + tt), 3)

    def h2h_vs_sf(other: str) -> str:
        w = l = t_cnt = 0
        details = []
        for g in games:
            if g["completed"] and {g["away"], g["home"]} == {"SF", other}:
                sf_sc = g["home_score"] if g["home"] == "SF" else g["away_score"]
                o_sc = g["away_score"] if g["home"] == "SF" else g["home_score"]
                if (sf_sc or 0) > (o_sc or 0):
                    w += 1
                    details.append(f"SF won {sf_sc}-{o_sc} (Wk {g['week']})")
                elif (o_sc or 0) > (sf_sc or 0):
                    l += 1
                    details.append(f"{other} won {o_sc}-{sf_sc} (Wk {g['week']})")
                else:
                    t_cnt += 1
                    details.append(f"Tied {sf_sc}-{o_sc} (Wk {g['week']})")
        return "; ".join(details) if details else "Did not play"

    def common_summary(other: str) -> dict:
        comm = sorted(season_opps("SF") & season_opps(other))
        res = {"opponents": comm, "count": len(comm)}
        for abbr, prefix in (("SF", "sf"), (other, "opp")):
            w = l = rem_c = 0
            rem_list = []
            for g in team_games(abbr):
                o = g["away"] if g["home"] == abbr else g["home"]
                if o not in comm:
                    continue
                if g["completed"]:
                    won = (g["home"] == abbr and (g["home_score"] or 0) > (g["away_score"] or 0)) or (
                        g["away"] == abbr and (g["away_score"] or 0) > (g["home_score"] or 0)
                    )
                    if won:
                        w += 1
                    else:
                        l += 1
                else:
                    rem_c += 1
                    rem_list.append(f"Wk {g['week']} vs {o}")
            res[f"{prefix}_rec"] = f"{w}-{l}"
            res[f"{prefix}_rem"] = rem_list
        return res

    # Identify live NFC #1 seed challengers vs mathematically eliminated on tiebreaker
    sf_sov = sov_for("SF")
    alive_challengers: list[dict] = []
    eliminated_notes: list[dict] = []

    nfc_others = [t for t in teams.values() if t["conference"] == "NFC" and t["abbr"] != "SF"]
    nfc_others.sort(key=lambda x: (-x["wins"], x["losses"]))

    for t in nfc_others:
        abbr = t["abbr"]
        rem_g = [g for g in games if not g["completed"] and abbr in (g["away"], g["home"])]
        max_w = t["wins"] + len(rem_g)
        if max_w < sf["wins"]:
            continue
        h2h_txt = h2h_vs_sf(abbr)
        comm = common_summary(abbr)
        t_sov = sov_for(abbr)

        # If max_wins == sf["wins"] and SF already beat them H2H (only 1 div winner can challenge SF), eliminated from #1!
        if max_w == sf["wins"] and h2h_txt.startswith("SF won"):
            eliminated_notes.append({
                "abbr": abbr,
                "name": t["name"],
                "record": t["record"],
                "max_wins": max_w,
                "reason": f"Max {max_w} wins; SF holds head-to-head tiebreaker ({h2h_txt}).",
            })
            continue

        # Plain-English tiebreaker verdict
        if abbr == "CHI":
            verdict = (
                "At 14-3: CHI wins Conf Record if SF's only win is KC (9-3 vs 10-2 NFC), "
                "and wins Common Games (5-1 vs 4-2) if SF's only win is ARI. "
                "If SF's only win is PHI, they tie 10-2 NFC & 5-1 Common Games -> final SOV decides "
                f"(currently SF {sf_sov:.3f} vs CHI {t_sov:.3f})."
            )
        elif abbr == "DET":
            verdict = (
                "DET wins any 14-3 tie with SF (DET finishes 6-0 in Common Games). "
                "Any 1 DET loss caps DET at 13 wins (eliminated from #1 as soon as SF gets 1 more win or tie)."
            )
        else:
            verdict = f"Conf: SF {sf['conf_record']} vs {abbr} {t['conf_record']} · SOV: SF {sf_sov:.3f} vs {abbr} {t_sov:.3f}."

        alive_challengers.append({
            "abbr": abbr,
            "name": t["name"],
            "division": t["division"],
            "record": t["record"],
            "current_seed": t["current_seed"],
            "wins": t["wins"],
            "losses": t["losses"],
            "max_wins": max_w,
            "seed1_prob": sim[abbr]["seed1_prob"],
            "conf_record": t["conf_record"],
            "h2h_vs_sf": h2h_txt,
            "common": comm,
            "sov": t_sov,
            "verdict": verdict,
            "remaining_count": len(rem_g),
        })

    challenger_abbrs = [c["abbr"] for c in alive_challengers]
    max_challenger_wins = max((c["max_wins"] for c in alive_challengers), default=0)
    magic_number = max(0, (max_challenger_wins + 1) - sf["wins"]) if alive_challengers else 0
    clinched_seed1 = (len(alive_challengers) == 0) or (sf.get("clincher") == "*")

    # Build dynamic week-by-week clinching scenarios
    weekly_scenarios: list[dict] = []

    # Check Week 16 status dynamically
    w16_sf_game = next((g for g in games if g["week"] == 16 and "SF" in (g["away"], g["home"])), None)
    w16_chi_game = next((g for g in games if g["week"] == 16 and "CHI" in (g["away"], g["home"])), None)
    w16_det_game = next((g for g in games if g["week"] == 16 and "DET" in (g["away"], g["home"])), None)
    combos = sim_meta.get("w16_combos") or {}

    if current_week <= 16:
        w16_sf_rem = bool(w16_sf_game and not w16_sf_game["completed"] and w16_sf_game["state"] != "post")
        w16_det_rem = bool(w16_det_game and not w16_det_game["completed"] and w16_det_game["state"] != "post")
        chi_w16_won = bool(
            w16_chi_game
            and w16_chi_game["completed"]
            and (
                (w16_chi_game["home"] == "CHI" and (w16_chi_game["home_score"] or 0) > (w16_chi_game["away_score"] or 0))
                or (w16_chi_game["away"] == "CHI" and (w16_chi_game["away_score"] or 0) > (w16_chi_game["home_score"] or 0))
            )
        )
        w16_can_clinch = (not chi_w16_won) and not clinched_seed1
        w16_paths: list[dict] = []

        if clinched_seed1:
            w16_status = "CLINCHED"
            w16_headline = "49ers have clinched the NFC #1 seed and first-round bye!"
        elif chi_w16_won:
            w16_status = "CANNOT CLINCH IN WEEK 16"
            w16_headline = (
                f"With Chicago now at {teams['CHI']['record']} (14-win ceiling with potential 10-2 NFC tiebreaker), "
                f"San Francisco's earliest possible clinch moves to Week 17."
            )
            if w16_sf_rem and w16_det_rem:
                w16_paths = [
                    {
                        "title": "Best-Case Week 16: SF beats KC + NYG beats DET",
                        "tag": "Ideal Setup",
                        "sf_seed1_after": combos.get("sf_W_det_L"),
                        "detail": (
                            "SF improves to 14-1 and DET (11-4) is ELIMINATED from #1 seed contention. "
                            "SF enters Week 17 needing just 1 win/tie vs PHI or @ ARI — OR 1 CHI loss/tie (vs DET or @ MIN)."
                        ),
                    },
                    {
                        "title": "SF beats KC + DET beats NYG",
                        "tag": "Likely",
                        "sf_seed1_after": combos.get("sf_W_det_W"),
                        "detail": (
                            "SF moves to 14-1 while CHI (12-3) and DET (12-3) set up a Week 17 head-to-head elimination clash. "
                            "SF clinches #1 outright in Week 17 with a win or tie vs PHI (or a DET/CHI tie)."
                        ),
                    },
                    {
                        "title": "KC beats SF + NYG beats DET",
                        "tag": "Still Controls Destiny",
                        "sf_seed1_after": combos.get("sf_L_det_L"),
                        "detail": (
                            "DET drops to 11-4 (13-win ceiling — eliminated from #1 as soon as SF earns 1 more win or tie; DET can only win #1 at 13-4 if SF loses all 3 remaining games and DET wins out). "
                            "SF (13-2) stays 1 full game ahead of CHI (12-3) and still controls its own destiny."
                        ),
                    },
                    {
                        "title": "Worst-Case Week 16: KC beats SF + DET beats NYG",
                        "tag": "Still Controls Destiny",
                        "sf_seed1_after": combos.get("sf_L_det_W"),
                        "detail": (
                            "SF drops to 13-2 while CHI & DET both sit at 12-3. SF STILL controls its own destiny: "
                            "winning Week 17 vs PHI and Week 18 @ ARI guarantees 15-2 and the #1 seed outright."
                        ),
                    },
                ]
        else:
            w16_status = "CAN CLINCH IN WEEK 16"
            w16_headline = "SF win + CHI loss/tie + DET loss/tie locks up the #1 seed in Week 16."

        # Only include Week 16 card if Week 16 still has remaining SF/challenger games (or SF already clinched)
        if clinched_seed1 or w16_sf_rem or w16_det_rem or w16_can_clinch:
            weekly_scenarios.append({
                "week": 16,
                "label": "Week 16 (Dec 25–28)",
                "can_clinch": w16_can_clinch,
                "status": w16_status,
                "headline": w16_headline,
                "paths": w16_paths,
            })

    # Week 17 Scenarios (dynamically adapted whether Week 16 is still live or completed!)
    if current_week <= 17 and not clinched_seed1:
        w16_done = bool(w16_sf_game and w16_sf_game["completed"])
        sf_at_14_already = sf["wins"] >= 14
        det_alive = "DET" in challenger_abbrs
        chi_alive = "CHI" in challenger_abbrs

        w17_paths = []
        if not w16_done:
            w17_paths.append({
                "title": "Path 1 (Win & In — Zero Help Needed): SF beats KC (Wk 16) + SF beats or ties PHI (Wk 17)",
                "tag": "Cleanest Clinch",
                "sf_seed1_after": 100.0,
                "detail": "Moves SF to 15-1 (or 14-1-1). Neither CHI nor DET can exceed 14 wins — 49ers lock up #1 seed & first-round bye before Week 18 even kicks off.",
            })
            w17_paths.append({
                "title": "Path 2 (Clinch Even With a Week 17 Loss): SF beats KC (Wk 16) + DET loses to NYG (Wk 16) + DET beats CHI (Wk 17)",
                "tag": "Challenger Collapse",
                "sf_seed1_after": 100.0,
                "detail": "DET (12-4) and CHI (12-4) both cap out at 13 wins while SF already holds 14 wins — clinched regardless of PHI @ SF.",
            })
            w17_paths.append({
                "title": "Path 3 (NFC North Tie): SF beats KC (Wk 16) + DET @ CHI ends in a Tie (Wk 17)",
                "tag": "Tie Scenario",
                "sf_seed1_after": 100.0,
                "detail": "A Week 17 tie caps CHI at 13-3-1 (13.5 wins max) and DET at 13-3-1 max — unreachable against a 14-win SF.",
            })
            w17_paths.append({
                "title": "Path 4 (After a Wk 16 Loss to KC): SF beats PHI (Wk 17) + DET loses to NYG (Wk 16) + DET beats CHI (Wk 17)",
                "tag": "Backup Wk 17 Clinch",
                "sf_seed1_after": 100.0,
                "detail": "SF improves to 14-2 (10-1 NFC) while both CHI and DET drop to 4 losses (max 13 wins) — clinched in Week 17.",
            })
        else:
            if sf_at_14_already:
                w17_paths.append({
                    "title": "Path 1 (Win & In): SF beats or ties PHI (Wk 17)",
                    "tag": "Cleanest Clinch",
                    "sf_seed1_after": 100.0,
                    "detail": f"Moves SF to {sf['wins']+1}-{sf['losses']} — mathematically unreachable by every NFC team.",
                })
            else:
                w17_paths.append({
                    "title": "Path 1: SF beats PHI (Wk 17) + CHI loses to DET (if DET already has 4 losses)",
                    "tag": "Clinch Path",
                    "sf_seed1_after": 100.0,
                    "detail": "SF moves to 14 wins while every NFC North contender is capped at 13 wins.",
                })
            if chi_alive and not det_alive and sf_at_14_already:
                w17_paths.append({
                    "title": "Path 2 (No SF Win Needed): CHI loses or ties vs DET (Wk 17)",
                    "tag": "Clinch on CHI Loss",
                    "sf_seed1_after": 100.0,
                    "detail": "DET is already eliminated from #1; any CHI loss or tie caps Chicago below 14 wins.",
                })

        weekly_scenarios.append({
            "week": 17,
            "label": "Week 17 (Jan 3, 2027)",
            "can_clinch": True,
            "status": f"PRIMARY CLINCH WEEK ({sim_meta.get('clinch_by_w17_prob', 0)}% chance clinched by end of Wk 17)",
            "headline": "SF hosts 4-11 Philadelphia (SF -16.5) at the exact same 1:25 PM PST window that DET visits CHI — guaranteeing at least one NFC North challenger takes a hit.",
            "paths": w17_paths,
        })

    # Week 18 Scenarios
    if not clinched_seed1:
        chi_sov_now = next((c["sov"] for c in alive_challengers if c["abbr"] == "CHI"), sov_for("CHI"))
        w18_paths = [
            {
                "title": "Win & In (if entering Wk 18 at 14-2): SF beats or ties ARI (@ State Farm Stadium)",
                "tag": "Outright Clinch",
                "sf_seed1_after": 100.0,
                "detail": "15 wins (or 14.5) guarantees the #1 seed outright over every NFC team regardless of CHI @ MIN or DET @ GB.",
            },
            {
                "title": "Scoreboard Help (requires SF to have 14 wins): Wk 17 DET/CHI winner loses in Wk 18 (MIN beats CHI OR GB beats DET)",
                "tag": "Clinch at 14 Wins",
                "sf_seed1_after": 100.0,
                "detail": (
                    "If SF has 14 wins, a Week 18 loss by the surviving 13-win NFC North leader caps both CHI and DET at 13 wins (mathematically unreachable). "
                    "Note: if SF loses out to 13-4, a 13-4 NFC North winner can still pass SF on Common Games (5-1 vs 4-2)."
                ),
            },
            {
                "title": "Tiebreaker Edge Cases (14-3 Tie): SF vs. CHI or DET",
                "tag": "Tiebreaker Watch",
                "sf_seed1_after": None,
                "detail": (
                    f"If SF finishes 14-3: (1) vs DET — DET wins any 14-3 tie (6-0 Common Games); "
                    f"(2) vs CHI if SF's only remaining win is KC — CHI wins Conference Record (10-2 vs 9-3); "
                    f"(3) vs CHI if SF's only remaining win is ARI — CHI wins Common Games (5-1 vs 4-2); "
                    f"(4) vs CHI if SF's only remaining win is PHI — tied 10-2 NFC & 5-1 Common Games, decided by final Strength of Victory "
                    f"(snapshot: SF {sf_sov:.3f} vs CHI {chi_sov_now:.3f}, which updates with final-week results)."
                ),
            },
        ]
        weekly_scenarios.append({
            "week": 18,
            "label": "Week 18 (Jan 9–10, 2027)",
            "can_clinch": True,
            "status": "FINAL REGULAR-SEASON SAFETY NET",
            "headline": "If still unclinched entering the finale, SF visits 4-10 Arizona (retractable roof) while Chicago travels to Minnesota and Detroit travels to Green Bay.",
            "paths": w18_paths,
        })

    scenarios_payload = {
        "clinched": clinched_seed1,
        "sf_record": sf["record"],
        "sf_conf_record": sf["conf_record"],
        "sf_sov": sf_sov,
        "sf_seed1_prob": sf_seed1_prob,
        "clinch_by_w17_prob": sim_meta.get("clinch_by_w17_prob", 0.0),
        "magic_number": magic_number,
        "max_challenger_wins": max_challenger_wins,
        "challengers": alive_challengers,
        "eliminated_notes": eliminated_notes,
        "weekly": weekly_scenarios,
    }

    # Build Challenger Games list (REMAINING uncompleted games ONLY involving any live NFC #1 seed challenger)
    challenger_set = set(challenger_abbrs)
    cond_map = sim_meta.get("cond_game") or {}
    raw_chal_games = [
        g for g in games
        if not g["completed"] and g["state"] != "post"
        and (g["away"] in challenger_set or g["home"] in challenger_set)
    ]
    raw_chal_games.sort(key=lambda x: (x["week"], x["date"]))

    # Enrich remaining challenger games with weather
    chal_wx_map: dict[str, dict] = {}
    if raw_chal_games:
        def get_chal_wx(g: dict) -> tuple[str, dict]:
            return g["id"], fetch_game_weather(g["home"], g["date"], g["venue"]["indoor"], None)

        with ThreadPoolExecutor(max_workers=4) as ex:
            chal_wx_map = dict(ex.map(get_chal_wx, raw_chal_games))

    challenger_games: list[dict] = []
    for g in raw_chal_games:
        a, h = g["away"], g["home"]
        g_clean = {k: v for k, v in g.items() if not k.startswith("_")}
        g_clean["away_name"] = teams[a]["name"]
        g_clean["home_name"] = teams[h]["name"]
        g_clean["away_record"] = teams[a]["record"]
        g_clean["home_record"] = teams[h]["record"]
        g_clean["away_seed"] = teams[a]["current_seed"] if teams[a]["current_seed"] <= 7 else None
        g_clean["home_seed"] = teams[h]["current_seed"] if teams[h]["current_seed"] <= 7 else None
        g_clean["away_is_challenger"] = a in challenger_set
        g_clean["home_is_challenger"] = h in challenger_set
        g_clean["both_challengers"] = (a in challenger_set) and (h in challenger_set)
        g_clean["weather"] = chal_wx_map.get(g["id"])

        cp = cond_map.get(g["id"]) or {}
        sf1_if_away = cp.get("sf_seed1_if_away_wins")
        sf1_if_home = cp.get("sf_seed1_if_home_wins")
        g_clean["sf_seed1_if_away_wins"] = sf1_if_away
        g_clean["sf_seed1_if_home_wins"] = sf1_if_home

        if g["completed"]:
            winner = h if (g["home_score"] or 0) > (g["away_score"] or 0) else a
            w_chal = winner in challenger_set
            g_clean["root_for_abbr"] = ""
            g_clean["root_for_label"] = f"Final: {winner} won"
            g_clean["impact_note"] = (
                f"{teams[winner]['short_name']} stayed alive in the NFC #1 seed race ({teams[winner]['record']})."
                if w_chal
                else f"Huge help for SF — challenger took a loss!"
            )
        elif g_clean["both_challengers"]:
            # Head-to-head challenger clash: root for whichever winner yields higher SF #1 seed % (or Tie!)
            if sf1_if_away is not None and sf1_if_home is not None:
                best = a if sf1_if_away >= sf1_if_home else h
                g_clean["root_for_abbr"] = best
                g_clean["root_for_label"] = f"Root for {best} (or Tie)"
                g_clean["impact_note"] = (
                    f"Head-to-head challenger clash: {a} win -> SF #1 Seed {sf1_if_away}% | "
                    f"{h} win -> SF #1 Seed {sf1_if_home}% (a tie caps both below 14 wins; guarantees a challenger setback if SF reaches 14 wins)."
                )
            else:
                g_clean["root_for_abbr"] = a
                g_clean["root_for_label"] = f"Root for {a} (or Tie)"
                g_clean["impact_note"] = "Head-to-head clash guarantees at least one NFC #1 seed challenger drops a game."
        else:
            root = a if h in challenger_set else h
            chal = h if h in challenger_set else a
            root_p = sf1_if_away if root == a else sf1_if_home
            chal_p = sf1_if_home if root == a else sf1_if_away
            g_clean["root_for_abbr"] = root
            g_clean["root_for_label"] = f"Root for {root}"
            if root_p is not None and chal_p is not None:
                delta = round(root_p - sf_seed1_prob, 1)
                sign = "+" if delta >= 0 else ""
                elim_txt = f" (caps {chal} at {teams[chal]['wins'] + len([x for x in games if not x['completed'] and chal in (x['away'], x['home'])]) - 1} wins — eliminated if SF reaches 14 wins!)" if teams[chal]["wins"] + len([x for x in games if not x["completed"] and chal in (x["away"], x["home"])]) - 1 <= sf["wins"] else ""
                g_clean["impact_note"] = (
                    f"If {root} wins -> SF #1 Seed {root_p}% ({sign}{delta} pp){elim_txt} · "
                    f"If {chal} wins -> SF #1 Seed {chal_p}%."
                )
            else:
                g_clean["impact_note"] = f"A {chal} loss drops their win ceiling and pushes SF closer to clinching #1."

        challenger_games.append(g_clean)

    return scenarios_payload, challenger_games


def build_playoffs_and_betting(source_dir: Path) -> dict:
    """Main entry point called by fetch_and_build.py."""
    teams, id_to_abbr = fetch_standings_and_fpi()
    current_week, games = fetch_full_season_games(teams)
    futures = fetch_futures(teams, id_to_abbr)
    sim, sim_meta = simulate_season(teams, games, trials=SIM_TRIALS)
    logos = ensure_team_logos(source_dir, sorted(teams.keys()))

    # Index futures by team abbreviation
    sb_odds_map = {r["abbr"]: r for r in futures.get("super_bowl", [])}
    conf_odds_map = {r["abbr"]: r for r in (futures.get("nfc", []) + futures.get("afc", []))}

    # Collect remaining opponents per team (flag live in-progress games explicitly!)
    rem_by_team: dict[str, list[dict]] = {a: [] for a in teams}
    for g in games:
        if not g["completed"] and g["state"] != "post":
            a, h = g["away"], g["home"]
            is_live = g["state"] == "in"
            rem_by_team[h].append({"week": g["week"], "opp": f"vs {a}", "opp_abbr": a, "win_prob": g["model_home_prob"], "is_live": is_live})
            rem_by_team[a].append({"week": g["week"], "opp": f"@ {h}", "opp_abbr": h, "win_prob": g["model_away_prob"], "is_live": is_live})

    # Merge simulation + futures + remaining schedule onto each team object
    conferences: dict[str, list[dict]] = {"NFC": [], "AFC": []}
    for abbr, t in teams.items():
        s = sim[abbr]
        t["seed1_prob"] = s["seed1_prob"]
        t["win_div_prob"] = s["win_div_prob"]
        t["make_playoffs_prob"] = s["make_playoffs_prob"]
        t["seed_probs"] = s["seed_probs"]
        t["most_likely_seed"] = s["most_likely_seed"]
        t["sim_proj_w"] = s["sim_proj_w"]
        t["sim_proj_l"] = s["sim_proj_l"]
        t["sb_odds"] = sb_odds_map.get(abbr, {}).get("odds", "")
        t["sb_market_prob"] = sb_odds_map.get(abbr, {}).get("fair_prob")
        t["conf_odds"] = conf_odds_map.get(abbr, {}).get("odds", "")
        t["remaining"] = sorted(rem_by_team.get(abbr, []), key=lambda x: x["week"])
        conferences[t["conference"]].append(t)

    for cname in ("NFC", "AFC"):
        conferences[cname].sort(key=lambda x: (x["current_seed"], -x["win_pct"], -x["pt_diff"]))

    # Current seeds 1-7 and Projected seeds 1-7
    nfc_curr_seeds = [t["abbr"] for t in conferences["NFC"][:7]]
    afc_curr_seeds = [t["abbr"] for t in conferences["AFC"][:7]]
    nfc_proj_seeds = build_projected_seeds(conferences["NFC"])
    afc_proj_seeds = build_projected_seeds(conferences["AFC"])

    brackets = {
        "projected": simulate_bracket(nfc_proj_seeds, afc_proj_seeds, teams),
        "current": simulate_bracket(nfc_curr_seeds, afc_curr_seeds, teams),
    }

    # Collect remaining 49ers games ONLY (venue, TV channels, live weather, and full betting odds)
    sf_upcoming: list[dict] = []
    for g in games:
        if "SF" not in (g["away"], g["home"]) or g["completed"] or g["state"] == "post":
            continue
        a, h = g["away"], g["home"]
        g_clean = {k: v for k, v in g.items() if not k.startswith("_")}
        g_clean["away_name"] = teams[a]["name"]
        g_clean["home_name"] = teams[h]["name"]
        g_clean["away_record"] = teams[a]["record"]
        g_clean["home_record"] = teams[h]["record"]
        g_clean["away_seed"] = teams[a]["current_seed"] if teams[a]["current_seed"] <= 7 else None
        g_clean["home_seed"] = teams[h]["current_seed"] if teams[h]["current_seed"] <= 7 else None
        g_clean["away_fpi"] = teams[a]["fpi"]
        g_clean["home_fpi"] = teams[h]["fpi"]
        g_clean["is_sf_home"] = h == "SF"
        opp = a if h == "SF" else h
        g_clean["opp_abbr"] = opp
        g_clean["opp_name"] = teams[opp]["name"]
        g_clean["opp_record"] = teams[opp]["record"]
        g_clean["opp_seed"] = teams[opp]["current_seed"] if teams[opp]["current_seed"] <= 7 else None
        g_clean["opp_division"] = teams[opp]["division"]
        sf_upcoming.append(g_clean)
    sf_upcoming.sort(key=lambda x: (x["week"], x["date"]))

    sf_team = teams.get("SF", {})
    sf_futures = {
        "provider": futures.get("provider", "DraftKings"),
        "super_bowl_odds": sf_team.get("sb_odds", ""),
        "super_bowl_market_prob": sf_team.get("sb_market_prob"),
        "super_bowl_fpi_prob": sf_team.get("fpi_win_sb"),
        "nfc_odds": sf_team.get("conf_odds", ""),
        "nfc_fpi_prob": sf_team.get("fpi_make_sb"),
        "seed1_prob": sf_team.get("seed1_prob"),
        "fpi": sf_team.get("fpi"),
        "fpi_rank": sf_team.get("fpi_rank"),
        "off_eff_rank": sf_team.get("off_eff_rank"),
        "def_eff_rank": sf_team.get("def_eff_rank"),
    }

    # Compact team ratings table for client-side interactive What-If Playoff Bracket!
    team_ratings = {
        abbr: {
            "abbr": abbr,
            "name": t["name"],
            "short_name": t["short_name"],
            "conf": t["conference"],
            "div": t["division"],
            "record": t["record"],
            "fpi": t["fpi"],
            "ppg": t["ppg"],
            "papg": t["papg"],
            "sb_odds": t["sb_odds"],
            "seed1_prob": t["seed1_prob"],
        }
        for abbr, t in teams.items()
    }

    sf_scenarios, challenger_games = build_seed1_scenarios_and_challengers(
        teams, games, current_week, sim, sim_meta
    )

    return {
        "season": SEASON_YEAR,
        "current_week": current_week,
        "sim_trials": SIM_TRIALS,
        "conferences": conferences,
        "brackets": brackets,
        "betting": {
            "current_week": current_week,
            "sf_upcoming": sf_upcoming,
            "sf_futures": sf_futures,
        },
        "sf_scenarios": sf_scenarios,
        "challenger_games": challenger_games,
        "team_ratings": team_ratings,
        "logos": logos,
    }


if __name__ == "__main__":
    here = Path(__file__).resolve().parent
    res = build_playoffs_and_betting(here)
    print(f"=== SEASON {res['season']} | WEEK {res['current_week']} | {res['sim_trials']} SIM TRIALS ===")
    for cname in ("NFC", "AFC"):
        print(f"\n--- {cname} PLAYOFF RACE ---")
        for t in res["conferences"][cname][:10]:
            rem = ", ".join(r["opp"] for r in t["remaining"])
            print(
                f"  #{t['current_seed']:2d} {t['abbr']:3s} {t['record']:6s} {t['clincher']:1s} | "
                f"#1 Seed: {t['seed1_prob']:5.1f}% | Div: {t['win_div_prob']:5.1f}% | "
                f"Playoffs: {t['make_playoffs_prob']:5.1f}% | FPI: {t['fpi']:+5.1f} | "
                f"SB: {t['sb_odds'] or '-':>5s} | Rem: {rem}"
            )
    pb = res["brackets"]["projected"]
    print("\n--- PROJECTED PLAYOFF BRACKET ---")
    for cname in ("nfc", "afc"):
        c = pb[cname]
        print(f"  {cname.upper()} Seeds: {[x['abbr'] for x in c['seeds']]} (Bye: {c['bye']['abbr']})")
        for g in c["wild_card"]:
            print(f"    WC : #{g['away_seed']} {g['away']} @ #{g['home_seed']} {g['home']} -> {g['winner']} ({g['spread']}, O/U {g['over_under']}, {g['proj_away_score']}-{g['proj_home_score']})")
        for g in c["divisional"]:
            print(f"    DIV: #{g['away_seed']} {g['away']} @ #{g['home_seed']} {g['home']} -> {g['winner']} ({g['spread']}, O/U {g['over_under']}, {g['proj_away_score']}-{g['proj_home_score']})")
        g = c["championship"]
        print(f"    CC : #{g['away_seed']} {g['away']} @ #{g['home_seed']} {g['home']} -> {g['winner']} ({g['spread']}, O/U {g['over_under']}, {g['proj_away_score']}-{g['proj_home_score']})")
    sb = pb["super_bowl"]
    print(f"  SUPER BOWL LXI: #{sb['home_seed']} {sb['home']} vs #{sb['away_seed']} {sb['away']} -> CHAMPION: {sb['winner']} ({sb['spread']}, O/U {sb['over_under']}, {sb['proj_home_score']}-{sb['proj_away_score']})")
    print(f"\nSF Hero SVG len: {len(res['logos'].get('sf_hero_svg', ''))}, Team PNGs cached: {len(res['logos'].get('teams', {}))}")
