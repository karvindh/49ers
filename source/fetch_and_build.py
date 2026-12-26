#!/usr/bin/env python3
"""Fetch, cross-check, and build the San Francisco 49ers 53-man active roster,
NFC/AFC Playoff Seeding & #1 Seed Probabilities, Betting Odds & Predictions,
and Interactive Super Bowl LXI Playoff Bracket HTML & JSON.

Sources (official multi-source verification):
  1. Primary Roster:  https://www.49ers.com/team/players-roster/
  2. Cross-Check:     https://www.nfl.com/teams/san-francisco-49ers/roster
  3. Transactions:    https://www.49ers.com/team/transactions/
  4. Injury Report:   https://www.49ers.com/team/injury-report/
  5. Standings/FPI/Odds/Futures: Public ESPN NFL APIs (DraftKings odds & futures,
     ESPN FPI ratings, Matchup Predictor, 18-week schedule) + official NFL club logos.

Usage:
  python3 fetch_and_build.py [--bump "note"] [--force-rebuild] [--json-summary]
"""
from __future__ import annotations

import argparse
import hashlib
import html as html_lib
import json
import os
import re
import sys
import time
import unicodedata
import urllib.request
from datetime import datetime, timezone
from html.parser import HTMLParser
from pathlib import Path
from zoneinfo import ZoneInfo

sys.path.insert(0, str(Path(__file__).resolve().parent))
import playoff_engine  # noqa: E402
try:
    import news_engine  # noqa: E402
except ImportError:
    news_engine = None  # type: ignore
try:
    from glossary_data import GLOSSARY_ITEMS  # noqa: E402
except ImportError:
    GLOSSARY_ITEMS = []  # type: ignore

PT = ZoneInfo("America/Los_Angeles")

URLS = {
    "niners_roster": "https://www.49ers.com/team/players-roster/",
    "nfl_roster": "https://www.nfl.com/teams/san-francisco-49ers/roster",
    "niners_transactions": "https://www.49ers.com/team/transactions/",
    "niners_injuries": "https://www.49ers.com/team/injury-report/",
    "espn_roster": "https://site.api.espn.com/apis/site/v2/sports/football/nfl/teams/sf/roster",
    "espn_depth": "https://site.api.espn.com/apis/site/v2/sports/football/nfl/teams/sf/depthcharts",
}

NFL_CLUB_DOMAINS: dict[str, str] = {
    "ARI": "www.azcardinals.com", "ATL": "www.atlantafalcons.com", "BAL": "www.baltimoreravens.com",
    "BUF": "www.buffalobills.com", "CAR": "www.panthers.com", "CHI": "www.chicagobears.com",
    "CIN": "www.bengals.com", "CLE": "www.clevelandbrowns.com", "DAL": "www.dallascowboys.com",
    "DEN": "www.denverbroncos.com", "DET": "www.detroitlions.com", "GB": "www.packers.com",
    "HOU": "www.houstontexans.com", "IND": "www.colts.com", "JAX": "www.jaguars.com",
    "KC": "www.chiefs.com", "LAC": "www.chargers.com", "LAR": "www.therams.com",
    "LV": "www.raiders.com", "MIA": "www.miamidolphins.com", "MIN": "www.vikings.com",
    "NE": "www.patriots.com", "NO": "www.neworleanssaints.com", "NYG": "www.giants.com",
    "NYJ": "www.newyorkjets.com", "PHI": "www.philadelphiaeagles.com", "PIT": "www.steelers.com",
    "SEA": "www.seahawks.com", "SF": "www.49ers.com", "TB": "www.buccaneers.com",
    "TEN": "www.tennesseetitans.com", "WSH": "www.commanders.com",
}


def compute_age_pt(dob_iso: str, ref_pt: datetime) -> int | None:
    """Compute exact integer age on ref_pt's Pacific calendar date from ISO DOB (YYYY-MM-DD...)."""
    m = re.match(r"^(\d{4})-(\d{2})-(\d{2})", (dob_iso or "").strip())
    if not m:
        return None
    y, mo, d = int(m.group(1)), int(m.group(2)), int(m.group(3))
    today = ref_pt.date()
    return today.year - y - ((today.month, today.day) < (mo, d))


def inches_to_ft_in(raw: str) -> str:
    s = (raw or "").strip()
    if s.isdigit():
        tot = int(s)
        if 60 <= tot <= 90:
            return f"{tot // 12}-{tot % 12}"
    return s

USER_AGENT = (
    "Mozilla/5.0 (Macintosh; Intel Mac OS X 10_15_7) "
    "AppleWebKit/537.36 (KHTML, like Gecko) Chrome/131.0.0.0 Safari/537.36"
)


def resolve_paths() -> tuple[Path, Path, Path]:
    here = Path(__file__).resolve().parent
    default_root = here.parent if here.name == "source" else here
    root = Path(os.environ.get("NINERS_ROSTER_DIR", str(default_root)))
    source_dir = root / "source" if (root / "source").is_dir() else root
    web_dir = root / "web"
    return root, source_dir, web_dir


def fetch_text(url: str, retries: int = 3, timeout: int = 18) -> str:
    last_err: Exception | None = None
    for attempt in range(1, retries + 1):
        try:
            req = urllib.request.Request(
                url,
                headers={
                    "User-Agent": USER_AGENT,
                    "Accept": "text/html,application/json;q=0.9,*/*;q=0.8",
                    "Accept-Language": "en-US,en;q=0.9",
                },
            )
            with urllib.request.urlopen(req, timeout=timeout) as resp:
                return resp.read().decode("utf-8", "replace")
        except Exception as exc:
            last_err = exc
            if attempt < retries:
                time.sleep(1.2 * attempt)
    raise RuntimeError(f"Failed to fetch {url}: {last_err}")


def norm_name(name: str) -> str:
    s = unicodedata.normalize("NFKD", name).encode("ascii", "ignore").decode("ascii")
    s = re.sub(r"\b(jr|sr|ii|iii|iv|v)\b\.?", "", s.lower())
    return re.sub(r"[^a-z]", "", s)


class TableParser(HTMLParser):
    def __init__(self) -> None:
        super().__init__()
        self.tables: list[dict] = []
        self._in_table = False
        self._in_row = False
        self._in_cell = False
        self._in_heading = False
        self._last_heading = ""
        self._cur_heading: list[str] = []
        self._cur_table: dict | None = None
        self._cur_row: list[str] = []
        self._cur_cell: list[str] = []
        self._cur_href = ""

    def handle_starttag(self, tag: str, attrs: list[tuple[str, str | None]]) -> None:
        ad = dict(attrs)
        if tag in ("h1", "h2", "h3", "h4"):
            self._in_heading = True
            self._cur_heading = []
        elif tag == "table":
            self._in_table = True
            self._cur_table = {"heading": self._last_heading, "rows": []}
        elif tag == "tr" and self._in_table:
            self._in_row = True
            self._cur_row = []
            self._cur_href = ""
        elif tag in ("td", "th") and self._in_row:
            self._in_cell = True
            self._cur_cell = []
        elif tag == "a" and self._in_cell and not self._cur_href and ad.get("href"):
            self._cur_href = ad["href"] or ""

    def handle_endtag(self, tag: str) -> None:
        if tag in ("h1", "h2", "h3", "h4") and self._in_heading:
            self._in_heading = False
            txt = " ".join("".join(self._cur_heading).split())
            if txt:
                self._last_heading = txt
        elif tag in ("td", "th") and self._in_cell:
            self._in_cell = False
            self._cur_row.append(" ".join("".join(self._cur_cell).split()))
        elif tag == "tr" and self._in_row:
            self._in_row = False
            if self._cur_row and self._cur_table is not None:
                self._cur_table["rows"].append({"cells": self._cur_row, "href": self._cur_href})
        elif tag == "table" and self._in_table:
            self._in_table = False
            if self._cur_table is not None:
                self.tables.append(self._cur_table)
                self._cur_table = None

    def handle_data(self, data: str) -> None:
        if self._in_heading:
            self._cur_heading.append(data)
        if self._in_cell:
            self._cur_cell.append(data)


def parse_tables(html_text: str) -> list[dict]:
    parser = TableParser()
    parser.feed(html_text)
    return parser.tables


def normalize_pos(pos_official: str, pos_nfl: str, pos_espn: str) -> tuple[str, str, str]:
    def clean(p: str) -> str:
        p = (p or "").strip().upper()
        aliases = {
            "PK": "K", "SAF": "S", "FS": "S", "SS": "S",
            "MLB": "LB", "ILB": "LB", "OLB": "LB", "WLB": "LB", "SLB": "LB",
            "NT": "DT", "T": "OT", "OG": "G",
        }
        return aliases.get(p, p)

    c_off, c_nfl, c_espn = clean(pos_official), clean(pos_nfl), clean(pos_espn)
    generic = {"", "OL", "DL", "DB", "DEF", "OFF", "ST"}
    # Prefer NFL.com specific position when it aligns with the club's official group (e.g. club DL + NFL DE -> DE, not ESPN LB!)
    group_members = {
        "DL": {"DE", "DT", "DL", "EDGE"},
        "OL": {"OT", "G", "C", "OL"},
        "DB": {"CB", "S", "DB"},
        "LB": {"LB"},
    }
    if c_off in group_members and c_nfl in group_members[c_off] and c_nfl not in generic:
        spec = c_nfl
    elif c_espn not in generic and (c_off not in group_members or c_espn in group_members[c_off]):
        spec = c_espn
    elif c_nfl not in generic:
        spec = c_nfl
    elif c_espn not in generic:
        spec = c_espn
    elif c_off:
        spec = c_off
    else:
        spec = c_nfl or c_espn or "UNK"

    if spec in ("QB",):
        return spec, "QB", "Offense"
    if spec in ("RB", "FB"):
        return spec, "RB/FB", "Offense"
    if spec in ("WR",):
        return spec, "WR", "Offense"
    if spec in ("TE",):
        return spec, "TE", "Offense"
    if spec in ("OT", "G", "C", "OL"):
        return spec, "OL", "Offense"
    if spec in ("DE", "DT", "DL", "EDGE"):
        return spec, "DL", "Defense"
    if spec in ("LB",):
        return spec, "LB", "Defense"
    if spec in ("CB", "S", "DB"):
        return spec, "DB", "Defense"
    if spec in ("K", "P", "LS"):
        return spec, "ST", "Special Teams"
    return spec, "Other", "Offense"


def parse_niners_roster(html_text: str) -> dict[str, list[dict]]:
    tables = parse_tables(html_text)
    sections: dict[str, list[dict]] = {
        "active": [], "injured_reserve": [], "reserve_other": [], "practice_squad": []
    }
    for tbl in tables:
        heading = tbl["heading"].strip()
        h_low = heading.lower()
        rows = tbl["rows"]
        if len(rows) < 2:
            continue
        header = [c.lower() for c in rows[0]["cells"]]
        if "player" not in header or "pos" not in header:
            continue

        if h_low == "active":
            bucket, list_label = "active", "Active"
        elif "injured" in h_low:
            bucket, list_label = "injured_reserve", "Reserve/Injured"
        elif "practice squad" in h_low:
            bucket, list_label = "practice_squad", "Practice Squad"
        elif "physically unable" in h_low or "pup" in h_low:
            bucket, list_label = "reserve_other", "Reserve/PUP"
        elif "non-football" in h_low or "nfi" in h_low:
            bucket, list_label = "reserve_other", "Reserve/NFI"
        elif "suspended" in h_low:
            bucket, list_label = "reserve_other", "Reserve/Suspended"
        elif "reserve" in h_low:
            bucket, list_label = "reserve_other", heading
        else:
            continue

        for r in rows[1:]:
            cells = r["cells"]
            if len(cells) < 8 or not cells[0]:
                continue
            href = r["href"]
            if href and href.startswith("/"):
                profile_url = "https://www.49ers.com" + href
            elif href and href.startswith("http"):
                profile_url = href
            else:
                profile_url = ""
            sections[bucket].append({
                "name": cells[0], "jersey": cells[1], "pos_official": cells[2],
                "height": cells[3], "weight": cells[4], "age": cells[5],
                "exp": cells[6], "college": cells[7], "roster_list": list_label,
                "profile_url": profile_url,
            })
    return sections


def parse_nfl_roster(html_text: str) -> dict[str, dict]:
    tables = parse_tables(html_text)
    active_keys: dict[str, str] = {}
    dev_by_norm: dict[str, dict] = {}
    terminated_keys: set[str] = set()
    by_norm: dict[str, dict] = {}
    status_counts: dict[str, int] = {}
    for tbl in tables:
        rows = tbl["rows"]
        if len(rows) < 2:
            continue
        header = [c.lower() for c in rows[0]["cells"]]
        if "player" not in header or "status" not in header:
            continue
        for r in rows[1:]:
            cells = r["cells"]
            if len(cells) < 4 or not cells[0]:
                continue
            name, no, pos, status = cells[0], cells[1], cells[2], cells[3].upper()
            ht_raw = cells[4] if len(cells) > 4 else ""
            wt_raw = cells[5] if len(cells) > 5 else ""
            exp_raw = cells[6] if len(cells) > 6 else ""
            col_raw = cells[7] if len(cells) > 7 else ""
            status_counts[status] = status_counts.get(status, 0) + 1
            k = norm_name(name)
            rec = {
                "name": name, "jersey": no, "pos": pos, "status": status,
                "height": inches_to_ft_in(ht_raw), "weight": wt_raw,
                "exp": exp_raw, "college": col_raw,
            }
            if status in ("ACT", "RES", "PUP", "NFI", "SUS", "DEV"):
                by_norm[k] = rec
            if status == "ACT":
                active_keys[k] = name
            elif status == "DEV":
                dev_by_norm[k] = rec
            elif status in ("TRT", "CUT", "WAV", "UFA", "RET"):
                terminated_keys.add(k)
    return {
        "active_keys": active_keys,
        "dev_by_norm": dev_by_norm,
        "terminated_keys": terminated_keys,
        "by_norm": by_norm,
        "status_counts": status_counts,
    }


def parse_transactions(html_text: str, limit: int = 45) -> list[dict]:
    tables = parse_tables(html_text)
    txs: list[dict] = []
    for tbl in tables:
        rows = tbl["rows"]
        if not rows:
            continue
        first = rows[0]["cells"]
        month = first[0] if len(first) == 1 else tbl["heading"]
        for r in rows[1:]:
            cells = r["cells"]
            if len(cells) >= 2 and cells[0] and cells[1]:
                txs.append({"month": month, "date": cells[0], "summary": cells[1]})
                if len(txs) >= limit:
                    return txs
    return txs


def parse_niners_injuries(html_text: str) -> dict:
    tables = parse_tables(html_text)
    if not tables:
        return {"days": ["Wed", "Thu", "Fri"], "players": []}
    tbl = tables[0]
    rows = tbl["rows"]
    if len(rows) < 2:
        return {"days": ["Wed", "Thu", "Fri"], "players": []}
    hdr = rows[0]["cells"]
    days = hdr[3:6] if len(hdr) >= 6 else ["Wed", "Thu", "Fri"]
    players = []
    for r in rows[1:]:
        cells = r["cells"]
        if len(cells) < 3 or not cells[0]:
            continue
        raw_gs = (cells[6] if len(cells) > 6 else "").strip().upper()
        gs_map = {"OUT": "Out", "DOUBTFUL": "Doubtful", "QUESTIONABLE": "Questionable"}
        game_status = gs_map.get(raw_gs, "")
        players.append({
            "name": cells[0], "pos": cells[1], "injury": cells[2],
            "practice": [
                cells[3] if len(cells) > 3 else "",
                cells[4] if len(cells) > 4 else "",
                cells[5] if len(cells) > 5 else "",
            ],
            "game_status": game_status,
        })
    return {"days": days, "players": players}


def parse_espn_data(roster_json: dict | None, depth_json: dict | None) -> dict:
    team_meta = {
        "team_name": "San Francisco 49ers", "season_year": 2026,
        "season_phase": "Regular Season", "record": "", "standing": "",
        "head_coach": "Kyle Shanahan",
    }
    by_norm: dict[str, dict] = {}
    if roster_json:
        t = roster_json.get("team", {})
        s = roster_json.get("season", {})
        team_meta["team_name"] = t.get("displayName") or team_meta["team_name"]
        team_meta["record"] = t.get("recordSummary") or ""
        team_meta["standing"] = t.get("standingSummary") or ""
        team_meta["season_year"] = s.get("year") or team_meta["season_year"]
        team_meta["season_phase"] = s.get("name") or team_meta["season_phase"]
        coaches = roster_json.get("coach") or []
        if coaches and isinstance(coaches, list):
            c0 = coaches[0]
            fn = f"{c0.get('firstName', '')} {c0.get('lastName', '')}".strip()
            if fn:
                team_meta["head_coach"] = fn
        for grp in roster_json.get("athletes", []):
            gname = grp.get("position", "")
            for item in grp.get("items", []):
                full = item.get("fullName", "")
                if not full:
                    continue
                injs = item.get("injuries") or []
                inj_status = injs[0].get("status", "") if injs else ""
                links = item.get("links") or []
                prof_url = links[0].get("href", "") if links and isinstance(links[0], dict) else ""
                exp_y = (item.get("experience") or {}).get("years")
                wt_v = item.get("weight")
                by_norm[norm_name(full)] = {
                    "name": full,
                    "group": gname,
                    "pos": item.get("position", {}).get("abbreviation", ""),
                    "status": item.get("status", {}).get("name", ""),
                    "injury_status": inj_status,
                    "dob": item.get("dateOfBirth", ""),
                    "weight": str(int(wt_v)) if isinstance(wt_v, (int, float)) else "",
                    "height": item.get("displayHeight", ""),
                    "age": str(item.get("age", "")) if item.get("age") is not None else "",
                    "exp": "R" if exp_y == 0 else (str(exp_y) if exp_y is not None else ""),
                    "college": (item.get("college") or {}).get("name", ""),
                    "jersey": str(item.get("jersey") or "").strip(),
                    "profile_url": prof_url,
                }

    depth_units: list[dict] = []
    player_roles: dict[str, dict] = {}
    if depth_json:
        unit_order = []
        for unit in depth_json.get("depthchart", []):
            raw_name = unit.get("name", "")
            low = raw_name.lower()
            if "special" in low:
                label, order_idx = "Special Teams", 2
            elif "4-3" in low or "3-4" in low or " d" in low or "def" in low:
                label, order_idx = "Defense", 1
            else:
                label, order_idx = "Offense", 0
            slots = []
            for pkey, pval in (unit.get("positions") or {}).items():
                pos_obj = pval.get("position") or {}
                abbr = (pos_obj.get("abbreviation") or pkey).upper()
                pname = pos_obj.get("displayName") or abbr
                athletes = []
                for rank, ath in enumerate(pval.get("athletes") or [], 1):
                    dname = ath.get("displayName", "")
                    if not dname:
                        continue
                    athletes.append({"name": dname, "rank": rank})
                    nk = norm_name(dname)
                    prev = player_roles.get(nk)
                    cand = {
                        "slot": abbr, "rank": rank,
                        "is_starter": (rank == 1 and label != "Special Teams") or (rank == 1 and abbr in ("PK", "K", "P", "LS")),
                        "unit": label, "label": f"{abbr}{rank}",
                    }
                    if prev is None or (prev["unit"] == "Special Teams" and label != "Special Teams") or (cand["rank"] < prev["rank"] and label == prev["unit"]):
                        player_roles[nk] = cand
                if athletes:
                    slots.append({"abbr": abbr, "name": pname, "athletes": athletes})
            unit_order.append((order_idx, {"unit": label, "formation": raw_name, "slots": slots}))
        unit_order.sort(key=lambda x: x[0])
        depth_units = [u for _, u in unit_order]

    return {
        "team": team_meta, "by_norm": by_norm,
        "depth_units": depth_units, "player_roles": player_roles,
    }


def reconcile_practice_squad(
    niners_ps: list[dict],
    nfl_data: dict,
    espn_by_norm: dict[str, dict],
) -> list[dict]:
    """Reconcile stale 49ers.com Practice Squad against NFL.com (DEV/TRT) + ESPN practiceSquad.

    - Removes players marked terminated/waived/cut on NFL.com AND absent from ESPN practiceSquad
      (e.g. Sincere McCormick released Dec 22 before 49ers.com table refreshed).
    - Adds players confirmed on BOTH NFL.com (status=DEV) AND ESPN practiceSquad
      (e.g. Milo Eifler signed Dec 23), keeping jersey blank rather than guessing.
    """
    term_keys: set[str] = nfl_data.get("terminated_keys") or set()
    nfl_dev: dict[str, dict] = nfl_data.get("dev_by_norm") or {}
    espn_ps_keys = {k for k, v in espn_by_norm.items() if (v.get("group") or "").lower() == "practicesquad"}

    reconciled: list[dict] = []
    present: set[str] = set()
    for p in niners_ps:
        k = norm_name(p["name"])
        if k in term_keys and k not in espn_ps_keys:
            continue  # Stale released PS player confirmed terminated on NFL.com & absent on ESPN
        reconciled.append(p)
        present.add(k)

    for k, nd in nfl_dev.items():
        if k in present or k not in espn_ps_keys:
            continue
        em = espn_by_norm.get(k, {})
        disp_h = em.get("height") or ""
        mh = re.match(r"(\d+)\s*'\s*(\d+)", disp_h)
        ht = nd.get("height") or (f"{mh.group(1)}-{mh.group(2)}" if mh else disp_h or "—")
        wt = nd.get("weight") or em.get("weight") or "—"
        exp_v = nd.get("exp") or em.get("exp") or "—"
        if exp_v == "0":
            exp_v = "R"
        reconciled.append({
            "name": nd.get("name") or em.get("name") or k,
            "jersey": nd.get("jersey") or em.get("jersey") or "",
            "pos_official": nd.get("pos") or em.get("pos") or "",
            "height": ht,
            "weight": wt,
            "age": em.get("age") or "—",
            "exp": exp_v,
            "college": nd.get("college") or em.get("college") or "—",
            "roster_list": "Practice Squad",
            "profile_url": em.get("profile_url") or "",
        })
        present.add(k)

    return reconciled


def enrich_players(
    players: list[dict],
    nfl_by_norm: dict[str, dict],
    espn_by_norm: dict[str, dict],
    player_roles: dict[str, dict],
    niners_inj_map: dict[str, dict],
    now_pt: datetime,
    is_active_list: bool = False,
) -> list[dict]:
    enriched = []
    for p in players:
        k = norm_name(p["name"])
        nm = nfl_by_norm.get(k, {})
        em = espn_by_norm.get(k, {})
        role = player_roles.get(k, {}) if is_active_list else {}
        inj = niners_inj_map.get(k, {})

        spec_pos, pos_group, unit = normalize_pos(
            p["pos_official"], nm.get("pos", ""), em.get("pos", "")
        )
        game_status = inj.get("game_status") or ""
        if not game_status and is_active_list:
            espn_inj = em.get("injury_status", "")
            if espn_inj in ("Out", "Doubtful", "Questionable"):
                game_status = espn_inj

        # Plausibility sanity check on weight (catches club typos like Timmy Horne "32 lb" -> NFL.com "312 lb")
        wt_str = (p["weight"] or "").strip()
        wt_num = int(wt_str) if wt_str.isdigit() else 0
        if not (140 <= wt_num <= 420):
            for fallback_wt in (nm.get("weight", ""), em.get("weight", "")):
                if str(fallback_wt).isdigit() and 140 <= int(fallback_wt) <= 420:
                    wt_str = str(int(fallback_wt))
                    wt_num = int(fallback_wt)
                    break

        # Exact Pacific-date age from ESPN dateOfBirth when available (prevents stale club ages & UTC birthday drift)
        age_str = (p["age"] or "").strip()
        dob_age = compute_age_pt(em.get("dob", ""), now_pt)
        if dob_age is not None and 18 <= dob_age <= 55:
            age_str = str(dob_age)
        age_num = int(age_str) if age_str.isdigit() else 0

        jersey_num = int(p["jersey"]) if p["jersey"].isdigit() else 999
        exp_num = 0 if p["exp"].upper() == "R" else (int(p["exp"]) if p["exp"].isdigit() else 0)

        enriched.append({
            "name": p["name"], "jersey": p["jersey"], "jersey_num": jersey_num,
            "pos": spec_pos, "pos_official": p["pos_official"], "pos_group": pos_group,
            "unit": unit, "height": p["height"], "weight": wt_str, "weight_num": wt_num,
            "age": age_str, "age_num": age_num, "exp": p["exp"], "exp_num": exp_num,
            "college": p["college"], "roster_list": p["roster_list"],
            "profile_url": p["profile_url"], "depth_slot": role.get("label", ""),
            "is_starter": bool(role.get("is_starter", False)),
            "injury_detail": inj.get("injury", ""), "practice": inj.get("practice", []),
            "game_status": game_status, "nfl_verified": k in nfl_by_norm,
        })
    enriched.sort(key=lambda x: (x["jersey_num"], x["name"]))
    return enriched


def reconcile_depth_chart(
    depth_units: list[dict],
    active_players: list[dict],
    ir_players: list[dict],
    reserve_other: list[dict],
    ps_players: list[dict],
) -> list[dict]:
    """Reconcile ESPN depth chart with live 49ers.com/NFL.com active & injury/provisional status.

    - Strictly enforces 11 projected starters on Offense (11-personnel default, 21-personnel toggle)
      and 11 projected starters on Defense (Base 4-3 default, Nickel 4-2-5 toggle).
    - Labels the 3 WR rows explicitly as WR (X), WR (Z), and WR (Slot).
    - Demotes OUT / provisional-OUT / IR / PUP / PS players out of the starter slot to the back
      of each row and promotes the next healthy active player to projected starter.
    - Updates each Active 53 player's `depth_slot` and `is_starter` to stay 100% consistent.
    """
    active_by_norm = {norm_name(p["name"]): p for p in active_players}
    ir_by_norm = {norm_name(p["name"]): p for p in (ir_players + reserve_other)}
    ps_by_norm = {norm_name(p["name"]): p for p in ps_players}

    unavail_prov_badges = {"OUT", "IR", "PUP", "WAIVED", "RELEASED", "SUSPENDED"}

    def is_act_out(p: dict) -> bool:
        if p.get("game_status") == "Out":
            return True
        prov = p.get("provisional")
        if prov:
            base = str(prov.get("badge", "")).rstrip("*").upper()
            if base in unavail_prov_badges:
                return True
        return False

    off_order = {"QB": 0, "RB": 1, "WR (X)": 2, "WR (Z)": 3, "WR (Slot)": 4, "TE": 5, "LT": 6, "LG": 7, "C": 8, "RG": 9, "RT": 10, "FB": 11}
    def_order = {"LDE": 0, "LDT": 1, "NT": 1, "RDT": 2, "RDE": 3, "WLB": 4, "LILB": 5, "MLB": 5, "RILB": 6, "SLB": 7, "LCB": 8, "RCB": 9, "SS": 10, "FS": 11, "NB": 12}
    st_order = {"PK": 0, "K": 0, "P": 1, "H": 2, "PR": 3, "KR": 4, "LS": 5}
    wr_labels = [
        ("WR (X)", "Wide Receiver — Split End (X)", ""),
        ("WR (Z)", "Wide Receiver — Flanker (Z)", ""),
        ("WR (Slot)", "Wide Receiver — Slot (3rd WR)", "slot_wr"),
    ]

    reconciled_units: list[dict] = []
    new_roles: dict[str, dict] = {}

    for u in depth_units:
        unit_name = u.get("unit", "")
        raw_slots = u.get("slots") or []
        raw_abbrs = {(s.get("abbr") or "").upper() for s in raw_slots}
        def_scheme = ""
        if unit_name == "Defense":
            form_low = (u.get("formation") or "").lower()
            def_scheme = "3-4" if ("3-4" in form_low or "NT" in raw_abbrs or "LILB" in raw_abbrs or "RILB" in raw_abbrs) else "4-3"
        wr_idx = 0
        prepared: list[dict] = []

        for s in raw_slots:
            abbr = (s.get("abbr") or "").upper()
            pname = s.get("name") or abbr
            disp_abbr = abbr
            pkg_role = ""

            if unit_name == "Offense":
                if abbr == "WR":
                    if wr_idx < len(wr_labels):
                        disp_abbr, pname, pkg_role = wr_labels[wr_idx]
                    else:
                        disp_abbr = f"WR{wr_idx + 1}"
                    wr_idx += 1
                elif abbr == "FB":
                    pkg_role = "fb_21"
            elif unit_name == "Defense":
                if abbr == "SLB":
                    pkg_role = "slb_base"
                elif abbr in ("NB", "NCB", "NICKEL"):
                    disp_abbr = "NB"
                    pkg_role = "nb_nickel"

            # Partition athletes preserving ESPN rank order within each bucket
            avail_active: list[dict] = []
            ps_list: list[dict] = []
            out_active: list[dict] = []
            ir_list: list[dict] = []
            other_list: list[dict] = []
            seen_k: set[str] = set()

            for a in s.get("athletes") or []:
                nk = norm_name(a.get("name", ""))
                if not nk or nk in seen_k:
                    continue
                seen_k.add(nk)
                orig_rank = int(a.get("rank", 99))
                if nk in active_by_norm:
                    ap = active_by_norm[nk]
                    rec = {"name": ap["name"], "orig_rank": orig_rank, "norm": nk, "availability": "out" if is_act_out(ap) else "available"}
                    if is_act_out(ap):
                        out_active.append(rec)
                    else:
                        avail_active.append(rec)
                elif nk in ps_by_norm:
                    pp = ps_by_norm[nk]
                    ps_list.append({"name": pp["name"], "orig_rank": orig_rank, "norm": nk, "availability": "ps"})
                elif nk in ir_by_norm:
                    ip = ir_by_norm[nk]
                    ir_list.append({"name": ip["name"], "orig_rank": orig_rank, "norm": nk, "availability": "ir"})
                else:
                    other_list.append({"name": a.get("name", ""), "orig_rank": orig_rank, "norm": nk, "availability": "other"})

            prepared.append({
                "abbr": abbr,
                "display_abbr": disp_abbr,
                "name": pname,
                "package_role": pkg_role,
                "avail_active": avail_active,
                "ps_list": ps_list,
                "out_active": out_active,
                "ir_list": ir_list,
                "other_list": other_list,
            })

        # Sort slots into clean football order
        if unit_name == "Offense":
            prepared.sort(key=lambda x: off_order.get(x["display_abbr"], 50))
        elif unit_name == "Defense":
            prepared.sort(key=lambda x: def_order.get(x["display_abbr"], 50))
        else:
            prepared.sort(key=lambda x: st_order.get(x["display_abbr"], 50))

        # Two-pass starter assignment within unit so no healthy player is double-promoted when avoidable
        is_default_sub = lambda sl: sl["package_role"] in ("fb_21", "nb_nickel")
        used_starters: set[str] = set()

        # Pass 1: Lock natural rank-1 available starters in primary 11 slots
        for sl in prepared:
            sl["starter_norm"] = ""
            if sl["avail_active"] and sl["avail_active"][0]["orig_rank"] == 1:
                if unit_name in ("Offense", "Defense") and not is_default_sub(sl):
                    sl["starter_norm"] = sl["avail_active"][0]["norm"]
                    used_starters.add(sl["starter_norm"])

        # Pass 2: Promote next available active player for injured/out primary slots (and sub-package / ST slots)
        for sl in prepared:
            if sl["starter_norm"] or not sl["avail_active"]:
                continue
            chosen_idx = 0
            if unit_name in ("Offense", "Defense") and not is_default_sub(sl):
                for idx, cand in enumerate(sl["avail_active"]):
                    if cand["norm"] not in used_starters:
                        chosen_idx = idx
                        break
            if chosen_idx > 0:
                chosen = sl["avail_active"].pop(chosen_idx)
                sl["avail_active"].insert(0, chosen)
            sl["starter_norm"] = sl["avail_active"][0]["norm"]
            if unit_name in ("Offense", "Defense") and not is_default_sub(sl):
                used_starters.add(sl["starter_norm"])

        final_slots: list[dict] = []
        for sl in prepared:
            ordered = sl["avail_active"] + sl["ps_list"] + sl["out_active"] + sl["ir_list"] + sl["other_list"]
            athletes_out: list[dict] = []
            avail_rank = 0
            for item in ordered:
                is_avail = item["availability"] == "available"
                if is_avail:
                    avail_rank += 1
                    is_proj_starter = (avail_rank == 1)
                else:
                    is_proj_starter = False
                athletes_out.append({
                    "name": item["name"],
                    "rank": avail_rank if is_avail else 99,
                    "is_projected_starter": is_proj_starter,
                    "availability": item["availability"],
                })

                # Update Active 53 table role badges cleanly
                nk = item["norm"]
                if nk not in active_by_norm:
                    continue
                if is_default_sub(sl):
                    sub_tag = "21 Pers." if sl["package_role"] == "fb_21" else "Nickel"
                    cand = {
                        "label": f"{sl['display_abbr']} ({sub_tag})" if is_avail else f"{sl['display_abbr']} · OUT",
                        "is_starter": False,
                        "priority": 2 if is_avail else 5,
                        "rank": avail_rank if is_avail else 99,
                        "unit": unit_name,
                    }
                elif unit_name == "Special Teams":
                    is_core_st = sl["display_abbr"] in ("PK", "K", "P", "LS")
                    cand = {
                        "label": f"{sl['display_abbr']}{avail_rank}" if is_avail else f"{sl['display_abbr']} · OUT",
                        "is_starter": bool(is_proj_starter and is_core_st),
                        "priority": 1 if (is_proj_starter and is_core_st) else (4 if is_avail else 6),
                        "rank": avail_rank if is_avail else 99,
                        "unit": unit_name,
                    }
                else:
                    cand = {
                        "label": f"{sl['display_abbr']}{avail_rank}" if is_avail else f"{sl['display_abbr']} · OUT",
                        "is_starter": bool(is_proj_starter),
                        "priority": 0 if is_proj_starter else (3 if is_avail else 5),
                        "rank": avail_rank if is_avail else 99,
                        "unit": unit_name,
                    }

                prev = new_roles.get(nk)
                if prev is None or (cand["priority"], cand["rank"]) < (prev["priority"], prev["rank"]):
                    new_roles[nk] = cand

            final_slots.append({
                "abbr": sl["abbr"],
                "display_abbr": sl["display_abbr"],
                "name": sl["name"],
                "package_role": sl["package_role"],
                "athletes": athletes_out,
            })

        has_avail_fb = any(
            sl["package_role"] == "fb_21" and any(a["availability"] == "available" for a in sl["athletes"])
            for sl in final_slots
        )
        has_avail_nb = any(
            sl["package_role"] == "nb_nickel" and any(a["availability"] == "available" for a in sl["athletes"])
            for sl in final_slots
        )
        unit_out = {
            "unit": unit_name,
            "formation": u.get("formation", ""),
            "slots": final_slots,
        }
        if unit_name == "Offense":
            unit_out["has_avail_fb"] = has_avail_fb
        elif unit_name == "Defense":
            unit_out["def_scheme"] = def_scheme
            unit_out["has_avail_nb"] = has_avail_nb
        reconciled_units.append(unit_out)

    for p in active_players:
        role = new_roles.get(norm_name(p["name"]))
        if role:
            p["depth_slot"] = role["label"]
            p["is_starter"] = bool(role["is_starter"])
        else:
            p["depth_slot"] = ""
            p["is_starter"] = False

    return reconciled_units


def fetch_next_opponent(sf_upcoming: list[dict], now_pt: datetime) -> dict | None:
    """Dynamically fetch the next 49ers opponent's roster, depth chart, and official club weekly injury report."""
    if not sf_upcoming:
        return None
    nxt = sf_upcoming[0]
    opp_abbr = (nxt.get("opp_abbr") or "").upper()
    if not opp_abbr:
        return None
    slug = opp_abbr.lower()
    event_id = nxt.get("id") or ""
    club_domain = NFL_CLUB_DOMAINS.get(opp_abbr, "")
    club_injury_url = f"https://{club_domain}/team/injury-report/" if club_domain else ""
    club_depth_url = f"https://{club_domain}/team/depth-chart" if club_domain else ""

    roster_url = f"https://site.api.espn.com/apis/site/v2/sports/football/nfl/teams/{slug}/roster"
    depth_url = f"https://site.api.espn.com/apis/site/v2/sports/football/nfl/teams/{slug}/depthcharts"
    summary_url = f"https://site.api.espn.com/apis/site/v2/sports/football/nfl/summary?event={event_id}" if event_id else ""

    roster_json = json.loads(fetch_text(roster_url))
    depth_json = json.loads(fetch_text(depth_url))

    # 1. Prefer the opponent's official NFL club weekly injury report (full Wed/Thu/Fri practice table!)
    club_inj_report = {"days": ["Wed", "Thu", "Fri"], "players": []}
    club_inj_ok = False
    if club_injury_url:
        try:
            club_inj_report = parse_niners_injuries(fetch_text(club_injury_url, retries=2, timeout=14))
            club_inj_ok = len(club_inj_report.get("players") or []) > 0
        except Exception as exc:
            print(f"Warning: official club injury report fetch failed for {opp_abbr}: {exc}", file=sys.stderr)

    club_inj_by_norm = {norm_name(p["name"]): p for p in (club_inj_report.get("players") or [])}

    # 2. Fetch ESPN game summary injury fallback/supplement
    summary_json = None
    if summary_url:
        try:
            summary_json = json.loads(fetch_text(summary_url))
        except Exception as exc:
            print(f"Warning: ESPN game summary injury fetch failed for {opp_abbr}: {exc}", file=sys.stderr)

    summary_inj_by_norm: dict[str, dict] = {}
    if summary_json:
        for team_blk in summary_json.get("injuries") or []:
            t_abbr = ((team_blk.get("team") or {}).get("abbreviation") or "").upper()
            if t_abbr != opp_abbr:
                continue
            for inj in team_blk.get("injuries") or []:
                ath = inj.get("athlete") or {}
                nm = ath.get("displayName") or ath.get("fullName") or ""
                if not nm:
                    continue
                det = inj.get("details") or {}
                itype = det.get("type") or ""
                idet = det.get("detail") or ""
                if itype and idet and idet.lower() != "not specified":
                    detail_str = f"{itype} ({idet})"
                else:
                    detail_str = itype or idet or ""
                raw_st = (inj.get("status") or "").strip()
                norm_st = raw_st if raw_st in ("Out", "Doubtful", "Questionable", "Injured Reserve") else ""
                summary_inj_by_norm[norm_name(nm)] = {
                    "status": norm_st,
                    "detail": detail_str,
                    "long_comment": (inj.get("longComment") or inj.get("shortComment") or "").strip(),
                }

    # Parse opponent roster groups
    active_players: list[dict] = []
    ir_players: list[dict] = []
    reserve_other: list[dict] = []
    ps_players: list[dict] = []

    team_info = roster_json.get("team") or {}
    coaches = roster_json.get("coach") or []
    head_coach = ""
    if coaches and isinstance(coaches, list):
        c0 = coaches[0]
        head_coach = f"{c0.get('firstName', '')} {c0.get('lastName', '')}".strip()

    def fmt_height(disp_h: str) -> str:
        m = re.match(r"(\d+)\s*'\s*(\d+)", disp_h or "")
        return f"{m.group(1)}-{m.group(2)}" if m else (disp_h or "—")

    for grp in roster_json.get("athletes") or []:
        gkey = (grp.get("position") or "").lower()
        for it in grp.get("items") or []:
            full = (it.get("fullName") or it.get("displayName") or "").strip()
            if not full:
                continue
            nk = norm_name(full)
            pos_abbr = ((it.get("position") or {}).get("abbreviation") or "").upper()
            spec_pos, pos_group, unit = normalize_pos(pos_abbr, pos_abbr, pos_abbr)
            jersey = str(it.get("jersey") or "").strip()
            wt = str(int(it["weight"])) if isinstance(it.get("weight"), (int, float)) else str(it.get("weight") or "—")
            dob_age = compute_age_pt(it.get("dateOfBirth") or "", now_pt)
            age = str(dob_age) if (dob_age is not None and 18 <= dob_age <= 55) else str(it.get("age") or "—")
            exp_y = (it.get("experience") or {}).get("years")
            exp_str = "R" if exp_y == 0 else (str(exp_y) if exp_y is not None else "—")
            college = ((it.get("college") or {}).get("name") or "—")
            links = it.get("links") or []
            prof_url = links[0].get("href", "") if links and isinstance(links[0], dict) else ""

            injs = it.get("injuries") or []
            roster_inj_st = (injs[0].get("status") or "").strip() if injs else ""
            c_inj = club_inj_by_norm.get(nk) or {}
            s_inj = summary_inj_by_norm.get(nk) or {}

            game_status = (
                c_inj.get("game_status")
                or (s_inj.get("status") if s_inj.get("status") in ("Out", "Doubtful", "Questionable") else "")
                or (roster_inj_st if roster_inj_st in ("Out", "Doubtful", "Questionable") else "")
            )
            # Prefer exact official club injury label (e.g. "Knee / Illness", "Elbow", "Knee")
            inj_detail = c_inj.get("injury") or s_inj.get("detail") or ""

            if gkey in ("offense", "defense", "specialteam"):
                bucket, rlist = active_players, "Active"
            elif gkey == "practicesquad":
                bucket, rlist = ps_players, "Practice Squad"
            elif gkey == "suspended":
                bucket, rlist = reserve_other, "Reserve/Suspended"
            else:
                if "pup" in roster_inj_st.lower():
                    bucket, rlist = reserve_other, "Reserve/PUP"
                else:
                    bucket, rlist = ir_players, "Reserve/Injured"

            bucket.append({
                "name": full,
                "jersey": jersey,
                "jersey_num": int(jersey) if jersey.isdigit() else 999,
                "pos": spec_pos,
                "pos_official": pos_abbr or spec_pos,
                "pos_group": pos_group,
                "unit": unit,
                "height": fmt_height(it.get("displayHeight") or ""),
                "weight": wt,
                "age": age,
                "exp": exp_str,
                "college": college,
                "roster_list": rlist,
                "profile_url": prof_url,
                "depth_slot": "",
                "is_starter": False,
                "injury_detail": inj_detail,
                "practice": c_inj.get("practice") or [],
                "game_status": game_status,
                "provisional": None,
                "nfl_verified": False,
                "team_name": nxt.get("opp_name") or team_info.get("displayName") or opp_abbr,
            })

    # Parse opponent depth chart using the exact same ESPN depth parser + reconcile_depth_chart
    espn_opp = parse_espn_data(None, depth_json)
    reconciled_depth = reconcile_depth_chart(
        espn_opp["depth_units"], active_players, ir_players, reserve_other, ps_players
    )

    # Build official weekly injury report rows (strictly separated from IR!)
    all_opp_by_norm = {}
    for lst_k, arr in (("opp_active", active_players), ("opp_reserve", ir_players + reserve_other), ("opp_ps", ps_players)):
        for p in arr:
            all_opp_by_norm.setdefault(norm_name(p["name"]), (lst_k, p))

    st_rank = {"Out": 0, "Doubtful": 1, "Questionable": 2, "": 3}
    inj_rows: list[dict] = []
    if club_inj_ok:
        for ip in club_inj_report["players"]:
            nk = norm_name(ip["name"])
            m_info = all_opp_by_norm.get(nk)
            p = m_info[1] if m_info else None
            modal_key = f"{m_info[0]}:{p['name']}" if m_info and p else ""
            inj_rows.append({
                "name": p["name"] if p else ip["name"],
                "jersey": p["jersey"] if p else "",
                "pos": ip.get("pos") or (p["pos"] if p else ""),
                "injury": ip.get("injury") or "",
                "practice": ip.get("practice") or ["", "", ""],
                "game_status": ip.get("game_status") or (p["game_status"] if p else ""),
                "roster_list": p["roster_list"] if p else "Active",
                "depth_slot": p["depth_slot"] if p else "",
                "modal_key": modal_key,
            })
        inj_rows.sort(key=lambda r: (st_rank.get(r["game_status"], 9), r["name"]))
        injury_source_label = f"Official {club_domain} Weekly Injury Report"
        injury_has_practice = True
    else:
        for p in active_players:
            if p["game_status"] in ("Out", "Doubtful", "Questionable"):
                inj_rows.append({
                    "name": p["name"], "jersey": p["jersey"], "pos": p["pos"],
                    "injury": p["injury_detail"] or "Injury Report",
                    "practice": [],
                    "game_status": p["game_status"], "roster_list": p["roster_list"],
                    "depth_slot": p["depth_slot"], "modal_key": f"opp_active:{p['name']}",
                })
        inj_rows.sort(key=lambda r: (st_rank.get(r["game_status"], 9), r["name"]))
        injury_source_label = "Game Designations (ESPN Fallback)"
        injury_has_practice = False

    # Separate IR summary list (NEVER mixed into weekly practice report!)
    ir_summary = [
        {
            "name": p["name"], "jersey": p["jersey"], "pos": p["pos"],
            "injury": p["injury_detail"] or "Injured Reserve",
            "roster_list": p["roster_list"], "modal_key": f"opp_reserve:{p['name']}",
        }
        for p in (ir_players + reserve_other)
    ]

    next_after = sf_upcoming[1] if len(sf_upcoming) > 1 else None
    next_after_label = (
        f"Week {next_after['week']} {'vs' if next_after.get('is_sf_home') else '@'} {next_after.get('opp_name')}"
        if next_after else "Playoffs / Postseason"
    )

    return {
        "abbr": opp_abbr,
        "name": nxt.get("opp_name") or team_info.get("displayName") or opp_abbr,
        "record": nxt.get("opp_record") or team_info.get("recordSummary") or "",
        "standing": team_info.get("standingSummary") or nxt.get("opp_division") or "",
        "seed": nxt.get("opp_seed"),
        "head_coach": head_coach,
        "week": nxt.get("week"),
        "short_name": nxt.get("short_name") or f"SF vs {opp_abbr}",
        "is_sf_home": bool(nxt.get("is_sf_home")),
        "tab_badge": f"{'vs' if nxt.get('is_sf_home') else '@'} {opp_abbr}",
        "kickoff_pt": nxt.get("kickoff_pt") or "",
        "venue": nxt.get("venue") or {},
        "channels": nxt.get("channels") or {},
        "weather": nxt.get("weather") or {},
        "spread_details": nxt.get("spread_details") or nxt.get("fpi_spread_str") or "",
        "over_under": nxt.get("over_under"),
        "next_after_label": next_after_label,
        "club_depth_url": club_depth_url,
        "club_injury_url": club_injury_url,
        "injury_days": club_inj_report.get("days") or ["Wed", "Thu", "Fri"],
        "injury_source_label": injury_source_label,
        "injury_has_practice": injury_has_practice,
        "active": active_players,
        "injured_reserve": ir_players,
        "reserve_other": reserve_other,
        "practice_squad": ps_players,
        "depth_chart": reconciled_depth,
        "injuries": inj_rows,
        "ir_summary": ir_summary,
        "out_count": sum(1 for r in inj_rows if r["game_status"] == "Out"),
        "questionable_count": sum(1 for r in inj_rows if r["game_status"] in ("Questionable", "Doubtful")),
    }


def compute_fingerprints(payload: dict) -> tuple[str, str]:
    """Return (roster_fingerprint, full_content_fingerprint).

    roster_fingerprint changes on actual roster/IR/PUP/PS/injury/transaction/record updates.
    full_content_fingerprint ALSO tracks NFL standings, #1 seed %, and live betting odds so
    Google Drive HTML stays fresh on game finals and line moves without noisy CHANGELOG spam.
    """
    roster_canon = {
        "team_record": payload["team"].get("record", ""),
        "team_standing": payload["team"].get("standing", ""),
        "active": [
            (p["name"], p["jersey"], p["pos"], p["game_status"], p["injury_detail"], p["depth_slot"])
            for p in payload["active"]
        ],
        "injured_reserve": [(p["name"], p["jersey"], p["pos"]) for p in payload["injured_reserve"]],
        "reserve_other": [(p["name"], p["jersey"], p["pos"], p["roster_list"]) for p in payload["reserve_other"]],
        "practice_squad": [(p["name"], p["jersey"], p["pos"]) for p in payload["practice_squad"]],
        "injury_report": payload["injury_report"],
        "transactions": payload["transactions"][:15],
    }
    roster_fp = hashlib.sha256(
        json.dumps(roster_canon, sort_keys=True, ensure_ascii=False).encode("utf-8")
    ).hexdigest()[:16]

    po = payload.get("playoffs") or {}
    nw = payload.get("news") or {}
    opp = payload.get("next_opponent") or {}
    po_canon = {
        "roster_fp": roster_fp,
        "week": po.get("current_week"),
        "opp": {
            "abbr": opp.get("abbr"),
            "week": opp.get("week"),
            "inj": [(x["name"], x["game_status"]) for x in (opp.get("injuries") or [])],
            "starters": [
                (u["unit"], s["display_abbr"], next((a["name"] for a in s["athletes"] if a.get("is_projected_starter")), ""))
                for u in (opp.get("depth_chart") or [])
                for s in (u.get("slots") or [])
            ],
        },
        "provisional": [
            (a["player"], a["badge"], a["source"]) for a in nw.get("provisional_alerts", [])
        ],
        "news_top": [it.get("title", "") for it in nw.get("items", [])[:5]],
        "confs": {
            cn: [
                (t["abbr"], t["current_seed"], t["record"], t["clincher"], round(t["seed1_prob"]), t["sb_odds"])
                for t in po.get("conferences", {}).get(cn, [])[:10]
            ]
            for cn in ("NFC", "AFC")
        },
        "sf_lines": [
            (g["id"], g["state"], g["spread_details"], g["over_under"], g["away_ml"], g["home_ml"], g["away_score"], g["home_score"])
            for g in po.get("betting", {}).get("sf_upcoming", [])
        ],
    }
    full_fp = hashlib.sha256(
        json.dumps(po_canon, sort_keys=True, ensure_ascii=False).encode("utf-8")
    ).hexdigest()[:16]
    return roster_fp, full_fp


def compute_diff(prev: dict | None, curr: dict) -> dict:
    if not prev:
        return {
            "initial": True,
            "summary": f"Initial verified roster build ({len(curr['active'])} Active, {len(curr['injured_reserve'])} IR, {len(curr['reserve_other'])} Reserve/Other, {len(curr['practice_squad'])} Practice Squad).",
            "bullets": [],
        }

    bullets: list[str] = []

    def diff_list(key: str, label: str) -> None:
        old_map = {norm_name(p["name"]): p for p in prev.get(key, [])}
        new_map = {norm_name(p["name"]): p for p in curr.get(key, [])}
        added = [new_map[k] for k in new_map if k not in old_map]
        removed = [old_map[k] for k in old_map if k not in new_map]
        if added:
            names = ", ".join(f"{p['pos']} {p['name']} (#{p['jersey']})" for p in added)
            bullets.append(f"{label} ADDED: {names}")
        if removed:
            names = ", ".join(f"{p['pos']} {p['name']} (#{p['jersey']})" for p in removed)
            bullets.append(f"{label} REMOVED: {names}")

    diff_list("active", "Active 53")
    diff_list("injured_reserve", "Reserve/IR")
    diff_list("reserve_other", "Reserve/PUP-NFI")
    diff_list("practice_squad", "Practice Squad")

    old_act = {norm_name(p["name"]): p for p in prev.get("active", [])}
    for p in curr.get("active", []):
        k = norm_name(p["name"])
        if k in old_act:
            op = old_act[k]
            if op.get("jersey") != p.get("jersey"):
                bullets.append(f"Jersey change: {p['name']} #{op.get('jersey')} -> #{p.get('jersey')}")
            if (op.get("game_status") or "") != (p.get("game_status") or ""):
                old_st = op.get("game_status") or "Clear"
                new_st = p.get("game_status") or "Clear"
                bullets.append(f"Injury status: {p['pos']} {p['name']} ({old_st} -> {new_st})")

    if prev.get("team", {}).get("record") != curr.get("team", {}).get("record"):
        bullets.append(
            f"Record updated: {prev.get('team', {}).get('record') or 'N/A'} -> {curr.get('team', {}).get('record') or 'N/A'}"
        )

    old_tx_set = {(t["date"], t["summary"]) for t in prev.get("transactions", [])}
    new_txs = [t for t in curr.get("transactions", [])[:10] if (t["date"], t["summary"]) not in old_tx_set]
    for t in new_txs:
        bullets.append(f"Transaction ({t['date']}): {t['summary']}")

    if not bullets:
        bullets.append("Live NFL standings, playoff odds, betting lines, or depth chart updated.")

    return {
        "initial": False,
        "summary": "; ".join(bullets[:4]) + (f" (+{len(bullets) - 4} more)" if len(bullets) > 4 else ""),
        "bullets": bullets,
    }


def render_html(payload: dict, default_layout: str = "auto") -> str:
    """Render self-contained, Drive-preview-safe interactive HTML Command Center.

    default_layout:
      - "auto": Desktop edition on wide viewports (>768px), Mobile Phone edition on phones (<=768px);
                also honors ?view=desktop / ?view=mobile and the built-in switcher.
      - "mobile": Boots directly into the dedicated Mobile Phone edition (used for 49ers_mobile.html).
    """
    data_json = json.dumps(payload, ensure_ascii=False).replace("</", "<\\/")
    glossary_json = json.dumps(GLOSSARY_ITEMS, ensure_ascii=False).replace("</", "<\\/")
    layout_default_js = json.dumps(default_layout)
    team = payload["team"]
    ver = payload["verification"]
    po = payload.get("playoffs") or {}
    logos = po.get("logos") or {}
    sf_hero_svg = logos.get("sf_hero_svg", "")
    active_count = len(payload["active"])

    title_str = f"San Francisco 49ers — {active_count}-Man Active Roster & Playoff Center ({team['season_year']})"
    title_esc = html_lib.escape(title_str)

    if sf_hero_svg:
        favicon_tag = f'<link rel="icon" type="image/svg+xml" href="{sf_hero_svg}">'
        hero_logo_html = (
            f'<img src="{sf_hero_svg}" alt="San Francisco 49ers Official Logo" '
            f'class="hero-logo" width="76" height="58">'
        )
    else:
        favicon_tag = ""
        hero_logo_html = '<span class="gold-pill">SF</span>'

    return f"""<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
{favicon_tag}
<title>{title_esc}</title>
<style>
  :root {{
    --scarlet: #AA0000;
    --scarlet-dark: #7A0000;
    --scarlet-soft: #FDF2F2;
    --gold: #B3995D;
    --gold-bright: #D4AF37;
    --gold-soft: #FAF6EC;
    --bg: #F5F4F0;
    --surface: #FFFFFF;
    --surface-2: #F9F8F5;
    --text: #1A1A1E;
    --text-muted: #5A5A66;
    --border: #E4E1DA;
    --ok-bg: #E8F6EE;
    --ok-fg: #146C3C;
    --warn-bg: #FEF5E6;
    --warn-fg: #9A5B00;
    --out-bg: #FCEAEA;
    --out-fg: #A81414;
    --info-bg: #EDF3FC;
    --info-fg: #1D4ED8;
    --nfc-accent: #1D4ED8;
    --afc-accent: #B91C1C;
    --shadow: 0 1px 3px rgba(18, 18, 22, 0.06), 0 4px 16px rgba(18, 18, 22, 0.04);
    --radius: 12px;
  }}
  [data-theme="dark"] {{
    --scarlet: #D62828;
    --scarlet-dark: #9B0A0A;
    --scarlet-soft: #2E1517;
    --gold: #CBB279;
    --gold-bright: #E2C578;
    --gold-soft: #292419;
    --bg: #101216;
    --surface: #1A1C22;
    --surface-2: #22252D;
    --text: #F2F2F5;
    --text-muted: #A3A6B3;
    --border: #2E323D;
    --ok-bg: #122E1E;
    --ok-fg: #5CE092;
    --warn-bg: #312510;
    --warn-fg: #F7BE59;
    --out-bg: #361717;
    --out-fg: #FF7B7B;
    --info-bg: #16243D;
    --info-fg: #7CB2FF;
    --nfc-accent: #60A5FA;
    --afc-accent: #F87171;
    --shadow: 0 2px 12px rgba(0, 0, 0, 0.35);
  }}
  * {{ box-sizing: border-box; }}
  body {{
    margin: 0;
    font-family: -apple-system, BlinkMacSystemFont, "Segoe UI", Roboto, "Helvetica Neue", Arial, sans-serif;
    background: var(--bg);
    color: var(--text);
    line-height: 1.45;
    -webkit-font-smoothing: antialiased;
  }}
  .hero {{
    background: linear-gradient(125deg, #5C0000 0%, #AA0000 50%, #780000 100%);
    color: #FFFFFF;
    border-bottom: 4px solid var(--gold);
    padding: 18px 24px 16px;
  }}
  .hero-inner {{
    max-width: 1380px;
    margin: 0 auto;
    display: flex;
    flex-wrap: wrap;
    align-items: center;
    justify-content: space-between;
    gap: 16px;
  }}
  .brand {{
    display: flex;
    align-items: center;
    gap: 14px;
  }}
  .hero-logo {{
    display: block;
    width: 76px;
    height: 58px;
    object-fit: contain;
    filter: drop-shadow(0 3px 8px rgba(0, 0, 0, 0.45));
    flex-shrink: 0;
  }}
  .brand h1 {{
    margin: 0;
    font-size: 1.5rem;
    font-weight: 800;
    letter-spacing: -0.02em;
  }}
  .brand-sub {{
    margin-top: 4px;
    font-size: 0.86rem;
    color: rgba(255, 255, 255, 0.9);
    display: flex;
    flex-wrap: wrap;
    align-items: center;
    gap: 8px;
  }}
  .gold-pill {{
    background: rgba(179, 153, 93, 0.28);
    border: 1px solid rgba(212, 175, 55, 0.72);
    color: #FFF4D2;
    padding: 2px 9px;
    border-radius: 999px;
    font-weight: 700;
    font-size: 0.76rem;
  }}
  .hero-right {{
    display: flex;
    flex-direction: column;
    align-items: flex-end;
    gap: 6px;
    font-size: 0.8rem;
  }}
  .hero-actions {{
    display: flex;
    align-items: center;
    gap: 8px;
    flex-wrap: wrap;
    justify-content: flex-end;
  }}
  .verify-badge {{
    display: inline-flex;
    align-items: center;
    gap: 6px;
    padding: 4px 11px;
    border-radius: 999px;
    font-weight: 700;
    font-size: 0.75rem;
    background: rgba(20, 108, 60, 0.92);
    border: 1px solid rgba(134, 239, 172, 0.55);
    color: #FFFFFF;
  }}
  .verify-badge.warn {{
    background: rgba(154, 91, 0, 0.92);
    border-color: rgba(253, 224, 71, 0.6);
  }}
  .theme-btn {{
    background: rgba(255, 255, 255, 0.14);
    border: 1px solid rgba(255, 255, 255, 0.3);
    color: #FFFFFF;
    border-radius: 999px;
    padding: 4px 12px;
    font-size: 0.75rem;
    font-weight: 600;
    cursor: pointer;
  }}
  .theme-btn:hover {{ background: rgba(255, 255, 255, 0.24); }}
  .timestamps {{
    color: rgba(255, 255, 255, 0.86);
    text-align: right;
    font-size: 0.75rem;
  }}

  .container {{
    max-width: 1380px;
    margin: 0 auto;
    padding: 16px 20px 44px;
  }}

  .kpi-grid {{
    display: grid;
    grid-template-columns: repeat(auto-fit, minmax(195px, 1fr));
    gap: 10px;
    margin-bottom: 16px;
  }}
  .kpi-card {{
    background: var(--surface);
    border: 1px solid var(--border);
    border-radius: var(--radius);
    padding: 12px 14px;
    text-align: left;
    cursor: pointer;
    box-shadow: var(--shadow);
    transition: transform 0.12s ease, border-color 0.12s ease;
    color: inherit;
    font: inherit;
  }}
  .kpi-card:hover {{ transform: translateY(-1px); border-color: var(--gold); }}
  .kpi-card.primary {{ border-left: 4px solid var(--scarlet); }}
  .kpi-card.gold-border {{ border-left: 4px solid var(--gold); }}
  .kpi-label {{
    font-size: 0.71rem;
    text-transform: uppercase;
    letter-spacing: 0.06em;
    color: var(--text-muted);
    font-weight: 700;
  }}
  .kpi-val {{
    font-size: 1.42rem;
    font-weight: 800;
    margin: 2px 0;
    letter-spacing: -0.02em;
  }}
  .kpi-sub {{
    font-size: 0.75rem;
    color: var(--text-muted);
  }}

  .tab-bar {{
    display: flex;
    flex-wrap: wrap;
    align-items: flex-end;
    gap: 12px 18px;
    border-bottom: 2px solid var(--border);
    margin-bottom: 16px;
    padding-bottom: 12px;
  }}
  .tab-group {{
    display: flex;
    flex-direction: column;
    gap: 5px;
    padding-right: 16px;
    border-right: 1px solid var(--border);
  }}
  .tab-group:last-child {{
    border-right: none;
    padding-right: 0;
  }}
  .tab-group-label {{
    font-size: 0.65rem;
    font-weight: 800;
    text-transform: uppercase;
    letter-spacing: 0.09em;
    color: var(--text-muted);
    padding-left: 2px;
  }}
  .tab-group-label.accent {{ color: var(--scarlet); }}
  .tab-group-btns {{
    display: flex;
    flex-wrap: wrap;
    gap: 6px;
  }}
  .tab-btn {{
    border: 1px solid var(--border);
    background: var(--surface);
    color: var(--text-muted);
    padding: 7px 12px;
    border-radius: 9px;
    font-size: 0.83rem;
    font-weight: 700;
    cursor: pointer;
    display: inline-flex;
    align-items: center;
    gap: 6px;
  }}
  .tab-btn:hover {{ border-color: var(--gold); color: var(--text); }}
  .tab-btn.active {{
    background: var(--scarlet);
    border-color: var(--scarlet);
    color: #FFFFFF;
  }}
  .tab-count {{
    background: rgba(128, 128, 128, 0.16);
    padding: 1px 7px;
    border-radius: 999px;
    font-size: 0.71rem;
  }}
  .tab-btn.active .tab-count {{ background: rgba(255, 255, 255, 0.24); color: #FFFFFF; }}
  .tab-new {{
    background: var(--gold);
    color: #1A1404;
    padding: 1px 6px;
    border-radius: 999px;
    font-size: 0.68rem;
    font-weight: 800;
  }}
  .tab-btn.active .tab-new {{ background: #FFF2C6; color: #5C0000; }}

  .controls-bar {{
    background: var(--surface);
    border: 1px solid var(--border);
    border-radius: var(--radius);
    padding: 12px 14px;
    margin-bottom: 14px;
    display: flex;
    flex-direction: column;
    gap: 10px;
    box-shadow: var(--shadow);
  }}
  .controls-row {{
    display: flex;
    flex-wrap: wrap;
    align-items: center;
    justify-content: space-between;
    gap: 10px;
  }}
  .pill-group {{ display: flex; flex-wrap: wrap; gap: 6px; align-items: center; }}
  .pill {{
    border: 1px solid var(--border);
    background: var(--surface-2);
    color: var(--text);
    padding: 5px 11px;
    border-radius: 999px;
    font-size: 0.79rem;
    font-weight: 600;
    cursor: pointer;
  }}
  .pill:hover {{ border-color: var(--gold); }}
  .pill.active {{ background: var(--scarlet); border-color: var(--scarlet); color: #FFFFFF; }}
  .pill.pos-pill.active {{ background: var(--gold); border-color: var(--gold); color: #1A1404; }}
  .search-wrap {{
    display: flex;
    align-items: center;
    gap: 8px;
    flex: 1;
    min-width: 220px;
    max-width: 360px;
  }}
  .search-input {{
    width: 100%;
    padding: 7px 12px;
    border-radius: 8px;
    border: 1px solid var(--border);
    background: var(--surface-2);
    color: var(--text);
    font-size: 0.85rem;
    outline: none;
  }}
  .search-input:focus {{ border-color: var(--scarlet); }}
  .view-toggle {{
    display: inline-flex;
    border: 1px solid var(--border);
    border-radius: 8px;
    overflow: hidden;
  }}
  .view-btn {{
    border: none;
    background: var(--surface-2);
    color: var(--text-muted);
    padding: 6px 11px;
    font-size: 0.78rem;
    font-weight: 700;
    cursor: pointer;
  }}
  .view-btn.active {{ background: var(--text); color: var(--surface); }}

  .table-card {{
    background: var(--surface);
    border: 1px solid var(--border);
    border-radius: var(--radius);
    overflow: hidden;
    box-shadow: var(--shadow);
  }}
  .table-scroll {{ overflow-x: auto; }}
  table {{ width: 100%; border-collapse: collapse; font-size: 0.86rem; }}
  thead th {{
    background: var(--surface-2);
    border-bottom: 2px solid var(--border);
    text-align: left;
    padding: 9px 11px;
    font-size: 0.72rem;
    text-transform: uppercase;
    letter-spacing: 0.05em;
    color: var(--text-muted);
    white-space: nowrap;
  }}
  th button.sort-btn {{
    background: none;
    border: none;
    color: inherit;
    font: inherit;
    text-transform: inherit;
    letter-spacing: inherit;
    cursor: pointer;
    padding: 0;
    display: inline-flex;
    align-items: center;
    gap: 4px;
  }}
  th button.sort-btn:hover {{ color: var(--scarlet); }}
  tbody td {{
    padding: 8px 11px;
    border-bottom: 1px solid var(--border);
    vertical-align: middle;
  }}
  tbody tr:last-child td {{ border-bottom: none; }}
  tbody tr:hover {{ background: var(--scarlet-soft); }}
  tbody tr.sf-highlight {{ background: var(--gold-soft); }}
  tbody tr.sf-highlight:hover {{ background: var(--scarlet-soft); }}
  tbody tr.cutoff-row td {{
    background: var(--surface-2);
    border-top: 2px dashed var(--scarlet);
    border-bottom: 2px dashed var(--scarlet);
    padding: 5px 12px;
    font-size: 0.72rem;
    font-weight: 800;
    text-transform: uppercase;
    letter-spacing: 0.08em;
    color: var(--scarlet);
    text-align: center;
  }}

  .tlogo {{
    width: 24px;
    height: 24px;
    object-fit: contain;
    vertical-align: middle;
    flex-shrink: 0;
  }}
  .tlogo-sm {{
    width: 19px;
    height: 19px;
    object-fit: contain;
    vertical-align: middle;
    flex-shrink: 0;
  }}
  .tlogo-lg {{
    width: 34px;
    height: 34px;
    object-fit: contain;
    flex-shrink: 0;
  }}
  .team-cell {{
    display: flex;
    align-items: center;
    gap: 8px;
    white-space: nowrap;
  }}

  .jersey-badge {{
    display: inline-flex;
    align-items: center;
    justify-content: center;
    min-width: 34px;
    height: 25px;
    padding: 0 6px;
    border-radius: 6px;
    background: var(--scarlet);
    color: #FFFFFF;
    font-weight: 800;
    font-size: 0.8rem;
    font-variant-numeric: tabular-nums;
  }}
  .jersey-badge.reserve {{ background: #525666; }}
  .jersey-badge.ps {{ background: #7C6635; }}
  .seed-badge {{
    display: inline-flex;
    align-items: center;
    justify-content: center;
    min-width: 26px;
    height: 24px;
    border-radius: 6px;
    font-weight: 800;
    font-size: 0.78rem;
    background: var(--surface-2);
    border: 1px solid var(--border);
    color: var(--text);
  }}
  .seed-badge.s1 {{
    background: linear-gradient(135deg, #AA0000, #D4AF37);
    border-color: #B3995D;
    color: #FFFFFF;
  }}
  .seed-badge.divlead {{
    background: var(--gold-soft);
    border-color: var(--gold);
    color: #6B4F0E;
  }}
  [data-theme="dark"] .seed-badge.divlead {{ color: var(--gold-bright); }}
  .seed-badge.wc {{
    background: var(--info-bg);
    border-color: transparent;
    color: var(--info-fg);
  }}
  .clinch-tag {{
    display: inline-block;
    margin-left: 4px;
    padding: 1px 5px;
    border-radius: 4px;
    font-size: 0.68rem;
    font-weight: 800;
    background: var(--ok-bg);
    color: var(--ok-fg);
    text-transform: uppercase;
  }}
  .clinch-tag.elim {{ background: var(--out-bg); color: var(--out-fg); }}

  .player-btn {{
    background: none;
    border: none;
    color: var(--text);
    font: inherit;
    font-weight: 700;
    padding: 0;
    cursor: pointer;
    text-align: left;
  }}
  .player-btn:hover {{ color: var(--scarlet); text-decoration: underline; }}
  .pos-tag {{
    display: inline-block;
    padding: 2px 7px;
    border-radius: 5px;
    font-size: 0.74rem;
    font-weight: 800;
    background: var(--gold-soft);
    color: var(--text);
    border: 1px solid var(--gold);
    min-width: 34px;
    text-align: center;
  }}
  .unit-tag {{ font-size: 0.74rem; font-weight: 600; color: var(--text-muted); }}
  .role-tag {{
    display: inline-flex;
    align-items: center;
    gap: 3px;
    padding: 2px 7px;
    border-radius: 5px;
    font-size: 0.72rem;
    font-weight: 700;
    background: var(--surface-2);
    border: 1px solid var(--border);
    color: var(--text-muted);
  }}
  .role-tag.starter {{ background: var(--gold-soft); border-color: var(--gold); color: #785A14; }}
  [data-theme="dark"] .role-tag.starter {{ color: var(--gold-bright); }}
  .status-pill {{
    display: inline-block;
    padding: 2px 8px;
    border-radius: 999px;
    font-size: 0.71rem;
    font-weight: 800;
    letter-spacing: 0.02em;
    white-space: nowrap;
  }}
  .status-ok {{ background: var(--ok-bg); color: var(--ok-fg); }}
  .status-out {{ background: var(--out-bg); color: var(--out-fg); }}
  .status-warn {{ background: var(--warn-bg); color: var(--warn-fg); }}
  .status-info {{ background: var(--info-bg); color: var(--info-fg); }}
  .status-prov {{
    background: var(--warn-bg);
    color: var(--warn-fg);
    border: 1.5px dashed var(--warn-fg);
  }}
  .prov-banner {{
    background: var(--warn-bg);
    border: 1.5px dashed var(--warn-fg);
    border-radius: var(--radius);
    padding: 12px 15px;
    margin-bottom: 14px;
    font-size: 0.84rem;
  }}
  .prov-banner-title {{
    font-weight: 800;
    color: var(--warn-fg);
    margin-bottom: 6px;
    display: flex;
    align-items: center;
    gap: 8px;
    flex-wrap: wrap;
  }}
  .news-stack {{
    display: flex;
    flex-direction: column;
    gap: 10px;
  }}
  .news-card {{
    background: var(--surface);
    border: 1px solid var(--border);
    border-radius: var(--radius);
    padding: 13px 16px;
    box-shadow: var(--shadow);
  }}
  .news-card.social-card {{ border-left: 4px solid var(--info-fg); }}
  .news-card.beat-card {{ border-left: 4px solid var(--scarlet); }}
  .news-card.prov-card {{ border: 1.5px dashed var(--warn-fg); background: var(--warn-bg); }}
  .news-meta {{
    display: flex;
    flex-wrap: wrap;
    justify-content: space-between;
    align-items: center;
    gap: 8px;
    font-size: 0.76rem;
    color: var(--text-muted);
    margin-bottom: 6px;
  }}
  .news-title {{
    font-size: 0.96rem;
    font-weight: 800;
    margin: 0 0 5px;
    color: var(--text);
  }}
  .news-body {{
    font-size: 0.85rem;
    color: var(--text);
    white-space: pre-line;
    margin-bottom: 8px;
  }}
  .news-link {{
    font-size: 0.78rem;
    font-weight: 700;
    color: var(--scarlet);
    text-decoration: none;
  }}
  .news-link:hover {{ text-decoration: underline; }}

  /* Progress Bars for Seeding & Odds */
  .prob-cell {{
    min-width: 94px;
  }}
  .prob-top {{
    display: flex;
    justify-content: space-between;
    font-size: 0.8rem;
    font-weight: 700;
    font-variant-numeric: tabular-nums;
    margin-bottom: 3px;
  }}
  .prob-track {{
    height: 6px;
    background: var(--border);
    border-radius: 999px;
    overflow: hidden;
  }}
  .prob-fill {{
    height: 100%;
    border-radius: 999px;
    background: var(--scarlet);
  }}
  .prob-fill.gold {{ background: linear-gradient(90deg, #B3995D, #AA0000); }}
  .prob-fill.ok {{ background: var(--ok-fg); }}
  .prob-fill.info {{ background: var(--info-fg); }}

  /* Conference Section Headers & #1 Seed Spotlight */
  .conf-section {{ margin-bottom: 22px; }}
  .conf-banner {{
    display: flex;
    flex-wrap: wrap;
    align-items: center;
    justify-content: space-between;
    gap: 12px;
    background: var(--surface);
    border: 1px solid var(--border);
    border-left: 5px solid var(--nfc-accent);
    border-radius: var(--radius);
    padding: 14px 16px;
    margin-bottom: 10px;
    box-shadow: var(--shadow);
  }}
  .conf-banner.afc {{ border-left-color: var(--afc-accent); }}
  .conf-title {{
    font-size: 1.08rem;
    font-weight: 800;
    display: flex;
    align-items: center;
    gap: 8px;
  }}
  .seed1-chips {{
    display: flex;
    flex-wrap: wrap;
    gap: 8px;
    align-items: center;
  }}
  .seed1-chip {{
    display: inline-flex;
    align-items: center;
    gap: 6px;
    padding: 4px 10px;
    border-radius: 999px;
    background: var(--surface-2);
    border: 1px solid var(--border);
    font-size: 0.8rem;
    font-weight: 700;
  }}
  .seed1-chip.lead {{
    background: var(--gold-soft);
    border-color: var(--gold);
  }}
  .stacked-bar {{
    width: 100%;
    height: 10px;
    border-radius: 999px;
    overflow: hidden;
    display: flex;
    background: var(--border);
    margin-top: 8px;
  }}
  .rem-chip {{
    display: inline-block;
    font-size: 0.71rem;
    padding: 2px 6px;
    border-radius: 5px;
    background: var(--surface-2);
    border: 1px solid var(--border);
    margin-right: 4px;
    white-space: nowrap;
  }}

  /* 49ers Remaining Games, Venue, TV, Weather & Odds Cards */
  .sf-futures-bar {{
    background: linear-gradient(135deg, var(--surface) 0%, var(--gold-soft) 100%);
    border: 1px solid var(--gold);
    border-left: 4px solid var(--scarlet);
    border-radius: var(--radius);
    padding: 12px 16px;
    margin-bottom: 16px;
    display: flex;
    flex-wrap: wrap;
    align-items: center;
    justify-content: space-between;
    gap: 12px;
    box-shadow: var(--shadow);
  }}
  .sf-fut-metrics {{
    display: flex;
    flex-wrap: wrap;
    gap: 14px;
    align-items: center;
  }}
  .sf-fut-item {{
    display: flex;
    flex-direction: column;
  }}
  .sf-fut-k {{
    font-size: 0.67rem;
    text-transform: uppercase;
    letter-spacing: 0.06em;
    color: var(--text-muted);
    font-weight: 700;
  }}
  .sf-fut-v {{
    font-size: 0.96rem;
    font-weight: 800;
  }}
  .sf-games-stack {{
    display: flex;
    flex-direction: column;
    gap: 16px;
  }}
  .sf-game-card {{
    background: var(--surface);
    border: 1px solid var(--border);
    border-radius: var(--radius);
    overflow: hidden;
    box-shadow: var(--shadow);
  }}
  .sf-game-card.next-up {{
    border: 2px solid var(--scarlet);
  }}
  .sfg-head {{
    background: var(--surface-2);
    border-bottom: 1px solid var(--border);
    padding: 13px 16px;
    display: flex;
    flex-wrap: wrap;
    align-items: center;
    justify-content: space-between;
    gap: 12px;
  }}
  .sf-game-card.next-up .sfg-head {{
    background: linear-gradient(90deg, var(--scarlet-soft) 0%, var(--gold-soft) 100%);
    border-bottom: 2px solid var(--gold);
  }}
  .sfg-matchup {{
    display: flex;
    flex-wrap: wrap;
    align-items: center;
    gap: 10px;
  }}
  .sfg-body {{
    padding: 14px 16px 16px;
    display: flex;
    flex-direction: column;
    gap: 12px;
  }}
  .sfg-info-grid {{
    display: grid;
    grid-template-columns: repeat(auto-fit, minmax(250px, 1fr));
    gap: 10px;
  }}
  .sfg-info-box {{
    background: var(--surface-2);
    border: 1px solid var(--border);
    border-radius: 10px;
    padding: 10px 12px;
    display: flex;
    align-items: flex-start;
    gap: 10px;
  }}
  .sfg-icon {{
    width: 34px;
    height: 34px;
    border-radius: 8px;
    background: var(--surface);
    border: 1px solid var(--border);
    display: flex;
    align-items: center;
    justify-content: center;
    flex-shrink: 0;
  }}
  .sfg-odds-grid {{
    display: grid;
    grid-template-columns: repeat(auto-fit, minmax(200px, 1fr));
    gap: 10px;
  }}
  .spot-box {{
    background: var(--surface);
    border: 1px solid var(--border);
    border-radius: 10px;
    padding: 10px 12px;
  }}
  .spot-box-label {{
    font-size: 0.69rem;
    text-transform: uppercase;
    letter-spacing: 0.06em;
    color: var(--text-muted);
    font-weight: 700;
  }}
  .spot-box-val {{
    font-size: 1.12rem;
    font-weight: 800;
    margin: 2px 0;
    font-variant-numeric: tabular-nums;
  }}
  .spot-box-sub {{ font-size: 0.74rem; color: var(--text-muted); }}
  .tv-badge {{
    display: inline-block;
    background: var(--scarlet);
    color: #FFFFFF;
    padding: 2px 8px;
    border-radius: 5px;
    font-weight: 800;
    font-size: 0.78rem;
    margin-right: 5px;
  }}
  /* Scenarios & Challenger Games */
  .scen-stack {{
    display: flex;
    flex-direction: column;
    gap: 16px;
  }}
  .scen-week-card {{
    background: var(--surface);
    border: 1px solid var(--border);
    border-radius: var(--radius);
    overflow: hidden;
    box-shadow: var(--shadow);
  }}
  .scen-week-card.clinch-week {{
    border: 2px solid var(--ok-fg);
  }}
  .scen-week-head {{
    background: var(--surface-2);
    border-bottom: 1px solid var(--border);
    padding: 12px 16px;
    display: flex;
    flex-wrap: wrap;
    justify-content: space-between;
    align-items: center;
    gap: 10px;
  }}
  .scen-week-card.clinch-week .scen-week-head {{
    background: linear-gradient(90deg, var(--ok-bg) 0%, var(--surface-2) 100%);
  }}
  .scen-week-body {{
    padding: 14px 16px;
    display: flex;
    flex-direction: column;
    gap: 10px;
  }}
  .scen-path {{
    background: var(--surface-2);
    border: 1px solid var(--border);
    border-left: 4px solid var(--gold);
    border-radius: 9px;
    padding: 11px 14px;
  }}
  .scen-path.clinch-100 {{
    border-left-color: var(--ok-fg);
  }}
  .scen-path-top {{
    display: flex;
    flex-wrap: wrap;
    justify-content: space-between;
    align-items: center;
    gap: 8px;
    margin-bottom: 4px;
  }}
  .root-badge {{
    display: inline-flex;
    align-items: center;
    gap: 6px;
    padding: 4px 11px;
    border-radius: 999px;
    background: var(--ok-bg);
    color: var(--ok-fg);
    border: 1px solid var(--ok-fg);
    font-weight: 800;
    font-size: 0.78rem;
  }}
  .root-badge.h2h {{
    background: var(--gold-soft);
    color: #785A14;
    border-color: var(--gold);
  }}
  [data-theme="dark"] .root-badge.h2h {{ color: var(--gold-bright); }}
  .root-badge.done {{
    background: var(--surface-2);
    color: var(--text-muted);
    border-color: var(--border);
  }}
  .impact-banner {{
    background: var(--gold-soft);
    border: 1px solid var(--gold);
    border-radius: 9px;
    padding: 9px 12px;
    font-size: 0.82rem;
    font-weight: 600;
  }}
  .chal-card {{
    background: var(--surface);
    border: 1px solid var(--border);
    border-radius: var(--radius);
    overflow: hidden;
    box-shadow: var(--shadow);
  }}
  .chal-card.h2h-clash {{
    border: 2px solid var(--scarlet);
  }}
  .chal-card.completed-card {{
    opacity: 0.88;
  }}
  .split-bar {{
    height: 8px;
    border-radius: 999px;
    overflow: hidden;
    display: flex;
    background: var(--border);
  }}
  .split-a {{ background: #64748B; }}
  .split-h {{ background: var(--scarlet); }}

  /* Playoff Bracket Diagram */
  .bracket-scroll {{
    overflow-x: auto;
    padding-bottom: 8px;
  }}
  .bracket-board {{
    display: grid;
    grid-template-columns: repeat(3, minmax(156px, 1fr)) minmax(212px, 1.28fr) repeat(3, minmax(156px, 1fr));
    gap: 10px;
    min-width: 1180px;
    align-items: stretch;
  }}
  .bk-col {{
    display: flex;
    flex-direction: column;
    gap: 10px;
  }}
  .bk-cards {{
    flex: 1;
    display: flex;
    flex-direction: column;
    justify-content: space-around;
    gap: 10px;
  }}
  .bk-col-head {{
    text-align: center;
    font-size: 0.72rem;
    font-weight: 800;
    text-transform: uppercase;
    letter-spacing: 0.06em;
    padding: 5px 8px;
    border-radius: 7px;
    background: var(--surface-2);
    border: 1px solid var(--border);
    color: var(--text-muted);
  }}
  .bk-col-head.afc {{ border-bottom: 2px solid var(--afc-accent); color: var(--afc-accent); }}
  .bk-col-head.nfc {{ border-bottom: 2px solid var(--nfc-accent); color: var(--nfc-accent); }}
  .bk-col-head.sb {{
    background: linear-gradient(135deg, #6E0000, #AA0000);
    color: #FFF4D2;
    border: 1px solid var(--gold);
  }}
  .bk-match {{
    background: var(--surface);
    border: 1px solid var(--border);
    border-radius: 10px;
    overflow: hidden;
    box-shadow: var(--shadow);
  }}
  .bk-match.sb-card {{
    border: 2px solid var(--gold);
    box-shadow: 0 6px 24px rgba(170, 0, 0, 0.16);
  }}
  .bk-match-head {{
    background: var(--surface-2);
    padding: 4px 8px;
    font-size: 0.67rem;
    font-weight: 700;
    color: var(--text-muted);
    display: flex;
    justify-content: space-between;
    border-bottom: 1px solid var(--border);
  }}
  .bk-team-btn {{
    width: 100%;
    border: none;
    background: transparent;
    color: var(--text);
    padding: 7px 8px;
    display: flex;
    align-items: center;
    justify-content: space-between;
    gap: 5px;
    cursor: pointer;
    font: inherit;
    font-size: 0.8rem;
    text-align: left;
    border-bottom: 1px solid var(--border);
  }}
  .bk-team-btn:last-of-type {{ border-bottom: none; }}
  .bk-team-btn:hover {{ background: var(--scarlet-soft); }}
  .bk-team-btn.winner {{
    background: var(--gold-soft);
    font-weight: 800;
  }}
  .bk-team-btn.winner .bk-score {{ color: var(--scarlet); font-weight: 900; }}
  .bk-team-left {{
    display: flex;
    align-items: center;
    gap: 5px;
    min-width: 0;
  }}
  .bk-seed {{
    font-size: 0.69rem;
    font-weight: 800;
    color: var(--text-muted);
    min-width: 14px;
  }}
  .bk-score {{
    font-variant-numeric: tabular-nums;
    font-weight: 700;
    font-size: 0.82rem;
  }}
  .bk-prob {{
    font-size: 0.68rem;
    color: var(--text-muted);
    font-variant-numeric: tabular-nums;
  }}
  .bk-odds {{
    background: var(--surface-2);
    border-top: 1px solid var(--border);
    padding: 4px 8px;
    font-size: 0.68rem;
    font-weight: 700;
    color: var(--text-muted);
    display: flex;
    justify-content: space-between;
    gap: 4px;
  }}
  .bk-bye {{
    background: var(--gold-soft);
    border: 1px dashed var(--gold);
    border-radius: 10px;
    padding: 8px 10px;
    font-size: 0.78rem;
  }}
  .sb-champ-banner {{
    background: linear-gradient(135deg, #6E0000 0%, #AA0000 60%, #8A6D29 100%);
    color: #FFFFFF;
    padding: 12px 10px;
    text-align: center;
    border-top: 2px solid var(--gold);
  }}
  .sb-champ-label {{
    font-size: 0.66rem;
    text-transform: uppercase;
    letter-spacing: 0.1em;
    color: #FFE9A8;
    font-weight: 800;
  }}
  .sb-champ-team {{
    margin-top: 5px;
    display: flex;
    align-items: center;
    justify-content: center;
    gap: 8px;
    font-size: 1.05rem;
    font-weight: 900;
  }}

  /* Position Grid, Depth Chart, Transactions, Practice Pills */
  .pos-grid {{
    display: grid;
    grid-template-columns: repeat(auto-fill, minmax(310px, 1fr));
    gap: 14px;
  }}
  .group-card {{
    background: var(--surface);
    border: 1px solid var(--border);
    border-radius: var(--radius);
    overflow: hidden;
    box-shadow: var(--shadow);
  }}
  .group-head {{
    background: var(--surface-2);
    border-bottom: 2px solid var(--gold);
    padding: 10px 14px;
    display: flex;
    justify-content: space-between;
    align-items: center;
    font-weight: 800;
    font-size: 0.9rem;
  }}
  .group-head .g-cnt {{
    background: var(--scarlet);
    color: #fff;
    border-radius: 999px;
    padding: 1px 8px;
    font-size: 0.74rem;
  }}
  .group-list {{ padding: 6px 10px; }}
  .group-row {{
    display: flex;
    align-items: center;
    justify-content: space-between;
    gap: 8px;
    padding: 7px 6px;
    border-bottom: 1px solid var(--border);
  }}
  .group-row:last-child {{ border-bottom: none; }}
  .group-left {{ display: flex; align-items: center; gap: 8px; min-width: 0; }}
  .group-meta {{ font-size: 0.74rem; color: var(--text-muted); }}

  .depth-grid {{
    display: grid;
    grid-template-columns: repeat(auto-fit, minmax(540px, 1fr));
    gap: 16px;
    align-items: start;
  }}
  .depth-st-card {{
    margin-top: 16px;
  }}
  .depth-st-grid {{
    display: grid;
    grid-template-columns: repeat(auto-fit, minmax(320px, 1fr));
  }}
  .depth-st-grid .depth-slot {{
    border-right: 1px solid var(--border);
  }}
  .field-section {{
    padding: 12px 14px 14px;
    background: var(--surface-2);
    border-top: 2px solid var(--gold);
  }}
  .field-head {{
    display: flex;
    flex-wrap: wrap;
    justify-content: space-between;
    align-items: center;
    gap: 6px;
    margin-bottom: 8px;
    font-size: 0.77rem;
    font-weight: 800;
    color: var(--text);
  }}
  .field-head-sub {{
    font-size: 0.71rem;
    font-weight: 600;
    color: var(--text-muted);
  }}
  .field-svg {{
    width: 100%;
    height: auto;
    display: block;
    border-radius: 10px;
    border: 2px solid #164A26;
    box-shadow: inset 0 0 18px rgba(0, 0, 0, 0.25), 0 2px 8px rgba(0, 0, 0, 0.14);
  }}
  .field-player {{
    cursor: pointer;
  }}
  .field-player:hover .fp-ring {{
    stroke: #FFE58F;
    stroke-width: 3.6;
  }}
  @media (max-width: 620px) {{
    .depth-grid {{ grid-template-columns: 1fr; }}
  }}
  .depth-slot {{
    display: flex;
    gap: 10px;
    padding: 8px 12px;
    border-bottom: 1px solid var(--border);
    align-items: flex-start;
  }}
  .depth-slot:last-child {{ border-bottom: none; }}
  .depth-pos {{
    min-width: 64px;
    font-weight: 800;
    font-size: 0.78rem;
    color: var(--scarlet);
    padding-top: 4px;
    white-space: nowrap;
  }}
  .depth-players {{ display: flex; flex-wrap: wrap; gap: 6px; flex: 1; align-items: center; }}
  .depth-chip {{
    display: inline-flex;
    align-items: center;
    gap: 5px;
    font: inherit;
    font-size: 0.79rem;
    padding: 3px 8px;
    border-radius: 6px;
    background: var(--surface-2);
    border: 1px solid var(--border);
    color: var(--text);
    cursor: pointer;
    text-align: left;
  }}
  .depth-chip:hover {{ border-color: var(--scarlet); }}
  .depth-chip.d1 {{ background: var(--gold-soft); border-color: var(--gold); font-weight: 700; }}
  .depth-chip.is-out {{
    background: var(--surface);
    border-color: rgba(168, 20, 20, 0.34);
    color: var(--text-muted);
  }}
  [data-theme="dark"] .depth-chip.is-out {{ border-color: rgba(255, 123, 123, 0.36); }}
  .depth-chip.is-prov {{
    background: var(--warn-bg);
    border: 1.5px dashed var(--warn-fg);
  }}
  .depth-chip.ir {{ opacity: 0.66; }}
  .depth-chip.ir .depth-name {{ text-decoration: line-through; }}
  .depth-num {{
    display: inline-flex;
    align-items: center;
    justify-content: center;
    min-width: 22px;
    padding: 0 4px;
    border-radius: 4px;
    font-size: 0.71rem;
    font-weight: 800;
    font-variant-numeric: tabular-nums;
    background: var(--surface);
    border: 1px solid var(--border);
    color: var(--text-muted);
    line-height: 1.45;
  }}
  .depth-chip.d1 .depth-num {{
    background: var(--scarlet);
    border-color: var(--scarlet);
    color: #FFFFFF;
  }}
  .depth-chip.is-out .depth-num {{
    background: var(--out-bg);
    border-color: transparent;
    color: var(--out-fg);
  }}
  .depth-chip .depth-badge {{
    padding: 1px 6px;
    font-size: 0.64rem;
    line-height: 1.3;
    text-decoration: none;
    display: inline-block;
  }}
  .depth-sub-divider {{
    background: var(--surface-2);
    border-top: 2px dashed var(--border);
    border-bottom: 1px solid var(--border);
    padding: 6px 12px;
    font-size: 0.69rem;
    font-weight: 800;
    text-transform: uppercase;
    letter-spacing: 0.06em;
    color: var(--text-muted);
    display: flex;
    justify-content: space-between;
    align-items: center;
    gap: 8px;
  }}
  .depth-legend {{
    background: var(--surface);
    border: 1px solid var(--border);
    border-radius: var(--radius);
    padding: 10px 14px;
    margin-bottom: 14px;
    font-size: 0.8rem;
    color: var(--text-muted);
    display: flex;
    flex-wrap: wrap;
    align-items: center;
    gap: 10px 16px;
    box-shadow: var(--shadow);
  }}
  .depth-form-toggle {{
    display: inline-flex;
    border: 1px solid var(--border);
    border-radius: 7px;
    overflow: hidden;
    background: var(--surface);
  }}
  .depth-form-btn {{
    border: none;
    background: transparent;
    color: var(--text-muted);
    padding: 3px 8px;
    font-size: 0.7rem;
    font-weight: 700;
    cursor: pointer;
  }}
  .depth-form-btn.active {{
    background: var(--scarlet);
    color: #FFFFFF;
  }}

  .tx-month {{ margin-bottom: 16px; }}
  .tx-month h3 {{
    margin: 0 0 8px;
    font-size: 0.92rem;
    color: var(--scarlet);
    text-transform: uppercase;
    letter-spacing: 0.05em;
  }}
  .tx-item {{
    background: var(--surface);
    border: 1px solid var(--border);
    border-radius: 9px;
    padding: 10px 14px;
    margin-bottom: 8px;
    display: flex;
    gap: 14px;
    align-items: baseline;
  }}
  .tx-date {{ font-weight: 800; font-size: 0.82rem; color: var(--gold); min-width: 48px; font-variant-numeric: tabular-nums; }}

  .prac-dnp {{ background: var(--out-bg); color: var(--out-fg); padding: 2px 7px; border-radius: 4px; font-weight: 800; font-size: 0.74rem; }}
  .prac-lp {{ background: var(--warn-bg); color: var(--warn-fg); padding: 2px 7px; border-radius: 4px; font-weight: 800; font-size: 0.74rem; }}
  .prac-fp {{ background: var(--ok-bg); color: var(--ok-fg); padding: 2px 7px; border-radius: 4px; font-weight: 800; font-size: 0.74rem; }}

  dialog {{
    border: 1px solid var(--border);
    border-radius: 14px;
    background: var(--surface);
    color: var(--text);
    padding: 0;
    max-width: 460px;
    width: calc(100% - 32px);
    box-shadow: 0 18px 50px rgba(0, 0, 0, 0.35);
  }}
  dialog::backdrop {{ background: rgba(0, 0, 0, 0.55); }}
  .dlg-head {{
    background: linear-gradient(125deg, #6E0000, #AA0000);
    color: #fff;
    padding: 16px 18px;
    border-bottom: 3px solid var(--gold);
    display: flex;
    justify-content: space-between;
    align-items: center;
  }}
  .dlg-close {{
    background: rgba(255, 255, 255, 0.2);
    border: none;
    color: #fff;
    border-radius: 999px;
    width: 30px;
    height: 30px;
    font-size: 1rem;
    cursor: pointer;
    font-weight: 700;
  }}
  .dlg-body {{ padding: 16px 18px 18px; }}
  .dlg-grid {{ display: grid; grid-template-columns: repeat(2, 1fr); gap: 10px; margin: 12px 0 14px; }}
  .dlg-stat {{ background: var(--surface-2); border: 1px solid var(--border); border-radius: 8px; padding: 8px 10px; }}
  .dlg-stat-l {{ font-size: 0.72rem; text-transform: uppercase; color: var(--text-muted); font-weight: 700; }}
  .dlg-stat-v {{ font-size: 0.95rem; font-weight: 700; margin-top: 2px; }}
  .ext-link {{
    display: inline-block;
    background: var(--scarlet);
    color: #fff;
    text-decoration: none;
    padding: 8px 14px;
    border-radius: 8px;
    font-weight: 700;
    font-size: 0.84rem;
  }}
  .ext-link:hover {{ background: var(--scarlet-dark); }}

  .footer {{
    margin-top: 28px;
    padding-top: 16px;
    border-top: 1px solid var(--border);
    display: flex;
    flex-wrap: wrap;
    justify-content: space-between;
    gap: 12px;
    font-size: 0.78rem;
    color: var(--text-muted);
  }}
  .footer a {{ color: var(--scarlet); text-decoration: none; font-weight: 600; }}
  .footer a:hover {{ text-decoration: underline; }}
  .empty-state {{ padding: 32px 16px; text-align: center; color: var(--text-muted); font-size: 0.9rem; }}
  .num {{ font-variant-numeric: tabular-nums; }}

  /* ── Layout Switcher (Desktop / Mobile) & Glossary Quick Button ── */
  .layout-switch {{
    display: inline-flex;
    align-items: center;
    background: rgba(0, 0, 0, 0.28);
    border: 1px solid rgba(255, 255, 255, 0.3);
    border-radius: 999px;
    padding: 2px;
    gap: 2px;
  }}
  .layout-btn {{
    background: transparent;
    border: none;
    color: rgba(255, 255, 255, 0.84);
    border-radius: 999px;
    padding: 3px 10px;
    font-size: 0.72rem;
    font-weight: 700;
    cursor: pointer;
    white-space: nowrap;
  }}
  .layout-btn.active {{
    background: #FFFFFF;
    color: #7A0000;
    box-shadow: 0 1px 3px rgba(0, 0, 0, 0.25);
  }}
  .hero-menu-btn {{
    display: none;
    background: rgba(255, 255, 255, 0.16);
    border: 1px solid rgba(255, 255, 255, 0.34);
    color: #FFFFFF;
    border-radius: 8px;
    padding: 5px 10px;
    font-size: 0.8rem;
    font-weight: 800;
    cursor: pointer;
  }}

  /* ── Universal Glossary Hover Tooltips (Desktop) & Tap Sheet (Mobile) ── */
  .has-tip {{
    cursor: help;
  }}
  th .has-tip,
  th.has-tip,
  .spot-box-label.has-tip,
  .sf-fut-k.has-tip,
  .kpi-label.has-tip,
  .inline-tip {{
    text-decoration: underline dotted var(--gold);
    text-underline-offset: 3px;
    text-decoration-thickness: 1.5px;
  }}
  #term-tooltip {{
    position: fixed;
    z-index: 9999;
    pointer-events: none;
    max-width: 320px;
    min-width: 210px;
    background: #17181E;
    color: #F4F4F7;
    border: 1px solid rgba(212, 175, 55, 0.6);
    border-top: 3px solid var(--gold-bright);
    border-radius: 10px;
    padding: 10px 12px;
    box-shadow: 0 14px 36px rgba(0, 0, 0, 0.42);
    font-size: 0.78rem;
    line-height: 1.42;
    opacity: 0;
    transform: translateY(4px);
    transition: opacity 0.11s ease, transform 0.11s ease;
    display: none;
  }}
  #term-tooltip.show {{
    display: block;
    opacity: 1;
    transform: translateY(0);
  }}
  .tt-top {{
    display: flex;
    align-items: center;
    justify-content: space-between;
    gap: 8px;
    margin-bottom: 4px;
  }}
  .tt-term {{
    background: #AA0000;
    color: #FFFFFF;
    padding: 1px 7px;
    border-radius: 5px;
    font-weight: 800;
    font-size: 0.72rem;
    letter-spacing: 0.02em;
  }}
  .tt-cat {{
    color: #E2C578;
    font-size: 0.67rem;
    font-weight: 700;
    text-transform: uppercase;
    letter-spacing: 0.06em;
  }}
  .tt-full {{
    font-weight: 800;
    font-size: 0.84rem;
    color: #FFFFFF;
    margin-bottom: 3px;
  }}
  .tt-desc {{
    color: #D4D6E0;
    font-size: 0.76rem;
  }}

  #mobile-tip-sheet {{
    position: fixed;
    left: 12px;
    right: 12px;
    bottom: 76px;
    z-index: 9998;
    background: #17181E;
    color: #F4F4F7;
    border: 1px solid rgba(212, 175, 55, 0.75);
    border-top: 3px solid var(--gold-bright);
    border-radius: 14px;
    padding: 13px 14px;
    box-shadow: 0 16px 40px rgba(0, 0, 0, 0.5);
    display: none;
  }}
  #mobile-tip-sheet.show {{ display: block; }}
  .mtip-close {{
    background: rgba(255, 255, 255, 0.15);
    border: none;
    color: #FFFFFF;
    border-radius: 999px;
    width: 26px;
    height: 26px;
    font-weight: 800;
    cursor: pointer;
    flex-shrink: 0;
  }}

  /* ── Glossary Tab Grid & Cards ── */
  .glossary-grid {{
    display: grid;
    grid-template-columns: repeat(auto-fill, minmax(300px, 1fr));
    gap: 10px;
  }}
  .glossary-card {{
    background: var(--surface);
    border: 1px solid var(--border);
    border-radius: 10px;
    padding: 12px 14px;
    box-shadow: var(--shadow);
    display: flex;
    flex-direction: column;
    gap: 5px;
  }}
  .glossary-card-head {{
    display: flex;
    align-items: center;
    justify-content: space-between;
    gap: 8px;
  }}
  .glossary-badge {{
    display: inline-flex;
    align-items: center;
    padding: 2px 9px;
    border-radius: 6px;
    background: var(--scarlet);
    color: #FFFFFF;
    font-weight: 800;
    font-size: 0.82rem;
    letter-spacing: 0.01em;
  }}
  .glossary-cat {{
    font-size: 0.68rem;
    font-weight: 700;
    text-transform: uppercase;
    letter-spacing: 0.05em;
    color: var(--gold);
    background: var(--gold-soft);
    border: 1px solid var(--border);
    padding: 1px 7px;
    border-radius: 999px;
  }}
  .glossary-full {{
    font-weight: 800;
    font-size: 0.9rem;
    color: var(--text);
  }}
  .glossary-desc {{
    font-size: 0.8rem;
    color: var(--text-muted);
    line-height: 1.45;
  }}

  /* ── Mobile Phone Edition UI Elements (Hidden in Desktop Mode) ── */
  .mobile-sub-bar,
  .mobile-bottom-nav,
  .mobile-drawer-backdrop,
  .mobile-edition-strip {{
    display: none;
  }}

  /* Mobile Card Components */
  .m-card-list {{
    display: flex;
    flex-direction: column;
    gap: 8px;
  }}
  .m-player-card {{
    background: var(--surface);
    border: 1px solid var(--border);
    border-radius: 11px;
    padding: 10px 12px;
    box-shadow: var(--shadow);
    display: flex;
    flex-direction: column;
    gap: 6px;
  }}
  .m-card-top {{
    display: flex;
    align-items: center;
    justify-content: space-between;
    gap: 8px;
  }}
  .m-card-left {{
    display: flex;
    align-items: center;
    gap: 9px;
    min-width: 0;
  }}
  .m-card-meta {{
    display: flex;
    flex-wrap: wrap;
    align-items: center;
    gap: 6px 10px;
    font-size: 0.74rem;
    color: var(--text-muted);
  }}
  .m-prac-row {{
    display: flex;
    flex-wrap: wrap;
    align-items: center;
    gap: 8px;
    font-size: 0.74rem;
    padding-top: 4px;
    border-top: 1px solid var(--border);
  }}
  .m-bk-tabs {{
    display: grid;
    grid-template-columns: repeat(4, 1fr);
    gap: 5px;
    margin-bottom: 12px;
  }}
  .m-bk-tab {{
    border: 1px solid var(--border);
    background: var(--surface);
    color: var(--text-muted);
    border-radius: 9px;
    padding: 8px 4px;
    font-size: 0.72rem;
    font-weight: 800;
    cursor: pointer;
    text-align: center;
  }}
  .m-bk-tab.active {{
    background: var(--scarlet);
    border-color: var(--scarlet);
    color: #FFFFFF;
  }}

  /* ═══════════════ DEDICATED MOBILE PHONE EDITION (data-layout="mobile") ═══════════════ */
  html[data-layout="mobile"] body {{
    background: var(--bg);
    padding-bottom: calc(74px + env(safe-area-inset-bottom, 0px));
  }}
  @media (min-width: 560px) {{
    html[data-layout="mobile"] {{
      background: #1C1E26;
    }}
    html[data-layout="mobile"] body {{
      max-width: 460px;
      margin: 0 auto;
      min-height: 100vh;
      box-shadow: 0 0 0 1px rgba(255, 255, 255, 0.12), 0 20px 60px rgba(0, 0, 0, 0.45);
      position: relative;
    }}
    html[data-layout="mobile"] .mobile-bottom-nav {{
      max-width: 460px;
      left: 50%;
      right: auto;
      width: 100%;
      transform: translateX(-50%);
    }}
    html[data-layout="mobile"] #mobile-tip-sheet {{
      max-width: 436px;
      left: 50%;
      right: auto;
      width: calc(100% - 24px);
      transform: translateX(-50%);
    }}
    html[data-layout="mobile"] .mobile-drawer {{
      max-width: 460px;
      margin: 0 auto;
    }}
  }}
  html[data-layout="mobile"] .mobile-edition-strip {{
    display: flex;
    align-items: center;
    justify-content: space-between;
    gap: 8px;
    background: #3D0000;
    color: #FFF4D2;
    font-size: 0.7rem;
    font-weight: 700;
    padding: 5px 12px;
    border-bottom: 1px solid rgba(212, 175, 55, 0.4);
  }}
  html[data-layout="mobile"] .hero {{
    position: sticky;
    top: 0;
    z-index: 40;
    padding: 10px 12px;
    border-bottom-width: 3px;
  }}
  html[data-layout="mobile"] .hero-inner {{
    flex-wrap: nowrap;
    gap: 8px;
  }}
  html[data-layout="mobile"] .brand {{
    gap: 9px;
    min-width: 0;
  }}
  html[data-layout="mobile"] .hero-logo {{
    width: 44px;
    height: 34px;
  }}
  html[data-layout="mobile"] .brand h1 {{
    font-size: 0.96rem;
    line-height: 1.15;
    white-space: nowrap;
    overflow: hidden;
    text-overflow: ellipsis;
  }}
  html[data-layout="mobile"] .brand-sub {{
    margin-top: 2px;
    font-size: 0.7rem;
    gap: 4px;
  }}
  html[data-layout="mobile"] .brand-sub .hide-mobile {{ display: none; }}
  html[data-layout="mobile"] .hero-right {{
    align-items: flex-end;
    flex-shrink: 0;
  }}
  html[data-layout="mobile"] .verify-badge,
  html[data-layout="mobile"] .timestamps,
  html[data-layout="mobile"] .hero-actions .layout-switch {{
    display: none;
  }}
  html[data-layout="mobile"] .hero-menu-btn {{
    display: inline-flex;
    align-items: center;
    gap: 4px;
  }}
  html[data-layout="mobile"] .theme-btn {{
    padding: 5px 9px;
    font-size: 0.72rem;
  }}
  html[data-layout="mobile"] .container {{
    padding: 10px 10px 24px;
  }}
  html[data-layout="mobile"] .kpi-grid {{
    display: flex;
    overflow-x: auto;
    scroll-snap-type: x mandatory;
    -webkit-overflow-scrolling: touch;
    gap: 8px;
    margin-bottom: 10px;
    padding-bottom: 4px;
  }}
  html[data-layout="mobile"] .kpi-grid::-webkit-scrollbar {{ height: 3px; }}
  html[data-layout="mobile"] .kpi-card {{
    flex: 0 0 156px;
    scroll-snap-align: start;
    padding: 9px 11px;
  }}
  html[data-layout="mobile"] .kpi-val {{ font-size: 1.12rem; }}
  html[data-layout="mobile"] .kpi-sub {{ font-size: 0.69rem; }}
  html[data-layout="mobile"] .tab-bar {{
    display: none;
  }}
  html[data-layout="mobile"] .mobile-sub-bar {{
    display: flex;
    overflow-x: auto;
    -webkit-overflow-scrolling: touch;
    gap: 6px;
    padding: 2px 0 10px;
    margin-bottom: 6px;
    border-bottom: 1px solid var(--border);
  }}
  html[data-layout="mobile"] .mobile-sub-bar::-webkit-scrollbar {{ display: none; }}
  html[data-layout="mobile"] .mobile-sub-pill {{
    flex-shrink: 0;
    border: 1px solid var(--border);
    background: var(--surface);
    color: var(--text-muted);
    padding: 6px 11px;
    border-radius: 999px;
    font-size: 0.77rem;
    font-weight: 700;
    cursor: pointer;
    display: inline-flex;
    align-items: center;
    gap: 5px;
    white-space: nowrap;
  }}
  html[data-layout="mobile"] .mobile-sub-pill.active {{
    background: var(--scarlet);
    border-color: var(--scarlet);
    color: #FFFFFF;
  }}
  html[data-layout="mobile"] .mobile-bottom-nav {{
    display: grid;
    grid-template-columns: repeat(5, 1fr);
    position: fixed;
    left: 0;
    right: 0;
    bottom: 0;
    z-index: 60;
    background: var(--surface);
    border-top: 2px solid var(--gold);
    padding: 5px 4px calc(6px + env(safe-area-inset-bottom, 0px));
    box-shadow: 0 -4px 20px rgba(0, 0, 0, 0.14);
  }}
  .mb-nav-btn {{
    background: none;
    border: none;
    color: var(--text-muted);
    display: flex;
    flex-direction: column;
    align-items: center;
    justify-content: center;
    gap: 2px;
    padding: 4px 2px;
    font-size: 0.65rem;
    font-weight: 700;
    cursor: pointer;
    border-radius: 8px;
  }}
  .mb-nav-btn svg {{
    width: 20px;
    height: 20px;
  }}
  .mb-nav-btn.active {{
    color: var(--scarlet);
    background: var(--scarlet-soft);
  }}
  html[data-layout="mobile"] .mobile-drawer-backdrop.open {{
    display: flex;
    align-items: flex-end;
    position: fixed;
    inset: 0;
    z-index: 80;
    background: rgba(0, 0, 0, 0.56);
  }}
  .mobile-drawer {{
    width: 100%;
    max-height: 84vh;
    overflow-y: auto;
    background: var(--surface);
    border-top: 3px solid var(--gold);
    border-radius: 18px 18px 0 0;
    padding: 14px 14px 24px;
    box-shadow: 0 -10px 40px rgba(0, 0, 0, 0.35);
  }}
  .drawer-head {{
    display: flex;
    align-items: center;
    justify-content: space-between;
    padding-bottom: 10px;
    margin-bottom: 12px;
    border-bottom: 1px solid var(--border);
  }}
  .drawer-group {{
    margin-bottom: 14px;
  }}
  .drawer-group-title {{
    font-size: 0.68rem;
    font-weight: 800;
    text-transform: uppercase;
    letter-spacing: 0.08em;
    color: var(--scarlet);
    margin-bottom: 6px;
  }}
  .drawer-grid {{
    display: grid;
    grid-template-columns: repeat(2, 1fr);
    gap: 7px;
  }}
  .drawer-item {{
    border: 1px solid var(--border);
    background: var(--surface-2);
    color: var(--text);
    border-radius: 10px;
    padding: 10px 10px;
    text-align: left;
    font-size: 0.8rem;
    font-weight: 700;
    cursor: pointer;
    display: flex;
    align-items: center;
    justify-content: space-between;
    gap: 6px;
  }}
  .drawer-item.active {{
    background: var(--scarlet);
    border-color: var(--scarlet);
    color: #FFFFFF;
  }}

  html[data-layout="mobile"] .depth-grid,
  html[data-layout="mobile"] .depth-st-grid,
  html[data-layout="mobile"] .pos-grid,
  html[data-layout="mobile"] .sfg-info-grid,
  html[data-layout="mobile"] .sfg-odds-grid,
  html[data-layout="mobile"] .glossary-grid {{
    grid-template-columns: 1fr !important;
  }}
  html[data-layout="mobile"] .controls-bar {{
    padding: 10px;
    gap: 8px;
  }}
  html[data-layout="mobile"] .search-wrap {{
    max-width: none;
    width: 100%;
    min-width: 0;
  }}
  html[data-layout="mobile"] .sf-futures-bar {{
    padding: 11px;
    gap: 10px;
  }}
  html[data-layout="mobile"] .sf-fut-metrics {{
    width: 100%;
    display: grid;
    grid-template-columns: repeat(2, 1fr);
    gap: 8px;
  }}
  html[data-layout="mobile"] .sfg-head {{
    padding: 10px 11px;
  }}
  html[data-layout="mobile"] .sfg-body {{
    padding: 11px;
  }}
  html[data-layout="mobile"] .depth-slot {{
    grid-template-columns: 62px 1fr;
    padding: 8px 10px;
  }}
  html[data-layout="mobile"] .depth-chip {{
    min-height: 32px;
    padding: 4px 8px;
  }}
  html[data-layout="mobile"] .field-head {{
    font-size: 0.72rem;
    padding: 7px 10px;
  }}
  html[data-layout="mobile"] .footer {{
    margin-top: 18px;
    padding-bottom: 12px;
    font-size: 0.72rem;
  }}

  @media (max-width: 720px) {{
    .hero-right {{ align-items: flex-start; }}
    .timestamps {{ text-align: left; }}
    .bet-grid {{ grid-template-columns: 1fr; }}
  }}
</style>
</head>
<body>
  <div class="mobile-edition-strip" id="mobile-edition-strip">
    <span>📱 Mobile Edition · Tap dotted terms for glossary</span>
    <button type="button" class="layout-btn active" id="strip-to-desktop" style="padding:2px 9px;font-size:0.68rem;flex-shrink:0;">Desktop</button>
  </div>
  <header class="hero">
    <div class="hero-inner">
      <div class="brand">
        {hero_logo_html}
        <div style="min-width:0;">
          <h1 id="hero-title">San Francisco 49ers — 53-Man Roster &amp; Playoff Center</h1>
          <div class="brand-sub" id="hero-sub"></div>
        </div>
      </div>
      <div class="hero-right">
        <div class="hero-actions">
          <span class="verify-badge {'warn' if ver['status'] != 'VERIFIED_MATCH' else ''}" id="verify-badge"></span>
          <div class="layout-switch" role="group" aria-label="Display Edition">
            <button type="button" class="layout-btn" data-set-layout="desktop" title="Switch to full Desktop Web Edition">Desktop</button>
            <button type="button" class="layout-btn" data-set-layout="mobile" title="Switch to Mobile Phone Edition">Mobile</button>
          </div>
          <button type="button" class="theme-btn" id="glossary-quick-btn" title="Open NFL &amp; Roster Glossary">Glossary</button>
          <button type="button" class="theme-btn" id="theme-toggle">Dark Mode</button>
          <button type="button" class="hero-menu-btn" id="mobile-menu-open" aria-label="Open All Sections">☰ Menu</button>
        </div>
        <div class="timestamps" id="hero-timestamps"></div>
      </div>
    </div>
  </header>

  <main class="container">
    <section class="kpi-grid" id="kpi-grid"></section>
    <nav class="tab-bar" id="tab-bar" aria-label="Dashboard Sections"></nav>
    <nav class="mobile-sub-bar" id="mobile-sub-bar" aria-label="Section Sub-Tabs"></nav>
    <section id="panel-root"></section>

    <footer class="footer">
      <div id="footer-sources">
        Official Sources:
        <a href="https://www.49ers.com/team/players-roster/" target="_blank" rel="noopener noreferrer">49ers.com Roster</a> ·
        <a href="https://www.nfl.com/teams/san-francisco-49ers/roster" target="_blank" rel="noopener noreferrer">NFL.com Roster</a> ·
        <a href="https://www.49ers.com/team/transactions/" target="_blank" rel="noopener noreferrer">49ers.com Transactions</a> ·
        <a href="https://www.49ers.com/team/injury-report/" target="_blank" rel="noopener noreferrer">49ers.com Injury Report</a> ·
        <a href="https://www.nfl.com/standings/playoff-picture" target="_blank" rel="noopener noreferrer">NFL.com Playoff Picture</a> ·
        <a href="https://www.espn.com/nfl/standings/_/view/playoff" target="_blank" rel="noopener noreferrer">ESPN Standings</a> ·
        <a href="https://www.espn.com/nfl/fpi" target="_blank" rel="noopener noreferrer">ESPN FPI</a> ·
        <a href="https://www.espn.com/nfl/futures" target="_blank" rel="noopener noreferrer">ESPN Futures &amp; Odds</a>
      </div>
      <div id="footer-meta"></div>
    </footer>
  </main>

  <nav class="mobile-bottom-nav" id="mobile-bottom-nav" aria-label="Mobile Navigation"></nav>
  <div class="mobile-drawer-backdrop" id="mobile-drawer-backdrop" aria-hidden="true">
    <div class="mobile-drawer" id="mobile-drawer" role="dialog" aria-label="All Sections"></div>
  </div>
  <div id="term-tooltip" role="tooltip"></div>
  <div id="mobile-tip-sheet" role="status" aria-live="polite"></div>

  <dialog id="player-dialog">
    <div class="dlg-head">
      <div>
        <div id="dlg-title" style="font-size:1.1rem;font-weight:800;"></div>
        <div id="dlg-sub" style="font-size:0.82rem;opacity:0.9;margin-top:2px;"></div>
      </div>
      <button type="button" class="dlg-close" id="dlg-close" aria-label="Close">×</button>
    </div>
    <div class="dlg-body" id="dlg-body"></div>
  </dialog>

<script>
const ROSTER_DATA = {data_json};
const GLOSSARY_ITEMS = {glossary_json};
const DEFAULT_LAYOUT_MODE = {layout_default_js};
const PO = ROSTER_DATA.playoffs || {{}};
const TEAM_LOGOS = (PO.logos && PO.logos.teams) || {{}};
const TEAM_RATINGS = PO.team_ratings || {{}};

const STATE = {{
  layout: "desktop",
  tab: "active",
  unit: "All",
  posGroup: "All",
  search: "",
  viewMode: "table",
  sortKey: "jersey_num",
  sortDir: "asc",
  reserveFilter: "All",
  txSearch: "",
  // Depth chart formation toggle (always strictly 11 starters on Offense & 11 on Defense)
  offFormation: "11",
  defFormation: "base",
  oppOffFormation: "11",
  oppDefFormation: "base",
  // Playoff Race, Challenger & News filters
  confView: "Both",
  showElim: false,
  chalFilter: "all",
  newsFilter: "all",
  newsSearch: "",
  // Playoff Bracket tab
  bracketMode: "projected",
  bracketPicks: {{}},
  mobileBracketRound: "wc",
  // Glossary tab
  glossaryCat: "All",
  glossarySearch: ""
}};

function esc(s) {{
  return String(s ?? "")
    .replace(/&/g, "&amp;")
    .replace(/</g, "&lt;")
    .replace(/>/g, "&gt;")
    .replace(/"/g, "&quot;");
}}

function teamLogo(abbr, cls = "tlogo") {{
  const uri = TEAM_LOGOS[abbr];
  if (!uri) return "";
  return `<img src="${{uri}}" alt="${{esc(abbr)}}" class="${{cls}}">`;
}}

function safeGetStorage(k) {{ try {{ return window.localStorage.getItem(k); }} catch (e) {{ return null; }} }}
function safeSetStorage(k, v) {{ try {{ window.localStorage.setItem(k, v); }} catch (e) {{}} }}

function initTheme() {{
  if (safeGetStorage("niners_theme") === "dark") document.documentElement.setAttribute("data-theme", "dark");
  updateThemeBtn();
  document.getElementById("theme-toggle").addEventListener("click", () => {{
    const isDark = document.documentElement.getAttribute("data-theme") === "dark";
    if (isDark) {{
      document.documentElement.removeAttribute("data-theme");
      safeSetStorage("niners_theme", "light");
    }} else {{
      document.documentElement.setAttribute("data-theme", "dark");
      safeSetStorage("niners_theme", "dark");
    }}
    updateThemeBtn();
  }});
}}

function updateThemeBtn() {{
  const isDark = document.documentElement.getAttribute("data-theme") === "dark";
  const btn = document.getElementById("theme-toggle");
  if (!btn) return;
  btn.textContent = isMobileLayout() ? (isDark ? "☀" : "🌙") : (isDark ? "Light Mode" : "Dark Mode");
  btn.title = isDark ? "Switch to Light Mode" : "Switch to Dark Mode";
}}

function isMobileLayout() {{
  return STATE.layout === "mobile";
}}

function detectInitialLayout() {{
  try {{
    const params = new URLSearchParams(window.location.search);
    const qv = (params.get("view") || "").toLowerCase();
    if (qv === "mobile" || qv === "phone") return "mobile";
    if (qv === "desktop") return "desktop";
  }} catch (e) {{}}
  if (DEFAULT_LAYOUT_MODE === "mobile") return "mobile";
  if (DEFAULT_LAYOUT_MODE === "desktop") return "desktop";
  const saved = safeGetStorage("niners_layout");
  if (saved === "mobile" || saved === "desktop") return saved;
  return window.innerWidth <= 768 ? "mobile" : "desktop";
}}

function applyLayoutAttr() {{
  document.documentElement.setAttribute("data-layout", STATE.layout);
  document.querySelectorAll("[data-set-layout]").forEach(btn => {{
    btn.classList.toggle("active", btn.getAttribute("data-set-layout") === STATE.layout);
  }});
  const h1 = document.getElementById("hero-title");
  if (h1) {{
    h1.textContent = isMobileLayout()
      ? "49ers Center"
      : "San Francisco 49ers — 53-Man Roster & Playoff Center";
  }}
  const glBtn = document.getElementById("glossary-quick-btn");
  if (glBtn) {{
    glBtn.textContent = isMobileLayout() ? "📖" : "Glossary";
  }}
  const menuBtn = document.getElementById("mobile-menu-open");
  if (menuBtn) {{
    menuBtn.textContent = "☰";
  }}
  updateThemeBtn();
}}

function setLayout(mode, persist = true) {{
  STATE.layout = mode === "mobile" ? "mobile" : "desktop";
  if (persist) safeSetStorage("niners_layout", STATE.layout);
  hideTermTooltip();
  hideMobileTip();
  closeMobileDrawer();
  applyLayoutAttr();
  renderHeader();
  renderKPIs();
  renderAll();
  window.scrollTo({{ top: 0, behavior: "instant" }});
}}

function initLayout() {{
  STATE.layout = detectInitialLayout();
  applyLayoutAttr();
  document.querySelectorAll("[data-set-layout]").forEach(btn => {{
    btn.addEventListener("click", () => setLayout(btn.getAttribute("data-set-layout"), true));
  }});
  const stripBtn = document.getElementById("strip-to-desktop");
  if (stripBtn) stripBtn.addEventListener("click", () => setLayout("desktop", true));
  const glBtn = document.getElementById("glossary-quick-btn");
  if (glBtn) glBtn.addEventListener("click", () => {{ STATE.tab = "glossary"; renderAll(); }});
  const mOpen = document.getElementById("mobile-menu-open");
  if (mOpen) mOpen.addEventListener("click", openMobileDrawer);
  const mBack = document.getElementById("mobile-drawer-backdrop");
  if (mBack) mBack.addEventListener("click", (e) => {{ if (e.target === mBack) closeMobileDrawer(); }});
}}

/* ===================== UNIVERSAL GLOSSARY & HOVER/TAP TOOLTIP ENGINE ===================== */
const GLOSSARY_MAP = new Map();
(function buildGlossaryMap() {{
  const addKey = (k, item) => {{
    const norm = String(k || "").trim().toUpperCase().replace(/\\s+/g, " ");
    if (!norm) return;
    if (!GLOSSARY_MAP.has(norm)) GLOSSARY_MAP.set(norm, item);
  }};
  (GLOSSARY_ITEMS || []).forEach(item => {{
    addKey(item.term, item);
    (item.aliases || []).forEach(a => addKey(a, item));
  }});
}})();

function lookupGlossary(rawText, ctxHint = "") {{
  if (!rawText) return null;
  let t = String(rawText).replace(/[▲▼★*]+$/g, "").trim();
  let up = t.toUpperCase().replace(/\\s+/g, " ");
  if (!up) return null;
  if (ctxHint === "odds" && (up === "PK" || up === "LINE: PK")) {{
    return GLOSSARY_MAP.get("PICK'EM (PK)") || null;
  }}
  if (GLOSSARY_MAP.has(up)) return GLOSSARY_MAP.get(up);
  // Strip trailing parentheticals like "Point Spread (DraftKings)" -> "POINT SPREAD"
  const noParen = up.replace(/\\s*\\([^)]*\\)\\s*$/g, "").trim();
  if (noParen && GLOSSARY_MAP.has(noParen)) return GLOSSARY_MAP.get(noParen);
  // Match leading depth slot like "QB1" or "WR1 · OUT" -> "QB1" -> "QB"
  const firstTok = up.split(/[\\s·/]+/)[0];
  if (firstTok && GLOSSARY_MAP.has(firstTok)) return GLOSSARY_MAP.get(firstTok);
  const stripNum = firstTok ? firstTok.replace(/\\d+$/, "") : "";
  if (stripNum && stripNum.length >= 2 && GLOSSARY_MAP.has(stripNum)) return GLOSSARY_MAP.get(stripNum);
  // Keyword fallbacks for composite headings/labels
  if (up.includes("OVER / UNDER") || up.startsWith("O/U")) return GLOSSARY_MAP.get("O/U") || null;
  if (up.includes("POINT SPREAD") || up.includes("PROJ SPREAD") || up.includes("MODEL SPREAD")) return GLOSSARY_MAP.get("POINT SPREAD") || null;
  if (up.includes("MONEYLINE") || up.startsWith("ML:")) return GLOSSARY_MAP.get("ML") || null;
  if (up.includes("FPI")) return GLOSSARY_MAP.get("FPI") || null;
  if (up.includes("MAGIC #")) return GLOSSARY_MAP.get("MAGIC #") || null;
  if (up.includes("COMMON GAMES")) return GLOSSARY_MAP.get("COMMON GAMES") || null;
  if (up.includes("PROVISIONAL")) return GLOSSARY_MAP.get("PROVISIONAL") || null;
  if (up.includes("RETRACTABLE ROOF")) return GLOSSARY_MAP.get("RETRACTABLE ROOF") || null;
  if (up.includes("SB LXI") || up.includes("SUPER BOWL LXI")) return GLOSSARY_MAP.get("SB LXI") || null;
  if (up === "#1 SEED %" || up === "NFC #1 SEED" || up === "NFC #1 SEED ODDS" || up === "NFC #1 SEED PROB") return GLOSSARY_MAP.get("SEED") || null;
  return null;
}}

let _ttActiveEl = null;
function showTermTooltip(el, item, clientX, clientY) {{
  const box = document.getElementById("term-tooltip");
  if (!box || !item) return;
  _ttActiveEl = el;
  box.innerHTML = `
    <div class="tt-top">
      <span class="tt-term">${{esc(item.term)}}</span>
      <span class="tt-cat">${{esc(item.cat)}}</span>
    </div>
    <div class="tt-full">${{esc(item.full)}}</div>
    <div class="tt-desc">${{esc(item.desc)}}</div>
  `;
  box.classList.add("show");
  positionTermTooltip(el, clientX, clientY);
}}

function positionTermTooltip(el, clientX, clientY) {{
  const box = document.getElementById("term-tooltip");
  if (!box || !box.classList.contains("show")) return;
  const rect = box.getBoundingClientRect();
  const vw = window.innerWidth;
  const vh = window.innerHeight;
  let anchorX = clientX;
  let anchorY = clientY;
  if (anchorX == null || anchorY == null) {{
    const er = el.getBoundingClientRect();
    anchorX = er.left + er.width / 2;
    anchorY = er.top;
  }}
  let left = anchorX - rect.width / 2;
  if (left < 10) left = 10;
  if (left + rect.width > vw - 10) left = Math.max(10, vw - rect.width - 10);
  let top = anchorY - rect.height - 14;
  if (top < 10) top = anchorY + 20;
  if (top + rect.height > vh - 10) top = Math.max(10, vh - rect.height - 10);
  box.style.left = `${{Math.round(left)}}px`;
  box.style.top = `${{Math.round(top)}}px`;
}}

function hideTermTooltip() {{
  _ttActiveEl = null;
  const box = document.getElementById("term-tooltip");
  if (box) box.classList.remove("show");
}}

function showMobileTip(item) {{
  const sheet = document.getElementById("mobile-tip-sheet");
  if (!sheet || !item) return;
  sheet.innerHTML = `
    <div style="display:flex;align-items:flex-start;justify-content:space-between;gap:10px;">
      <div>
        <div class="tt-top" style="justify-content:flex-start;">
          <span class="tt-term">${{esc(item.term)}}</span>
          <span class="tt-cat">${{esc(item.cat)}}</span>
        </div>
        <div class="tt-full">${{esc(item.full)}}</div>
        <div class="tt-desc">${{esc(item.desc)}}</div>
        <button type="button" id="mtip-open-glossary" style="margin-top:8px;background:rgba(212,175,55,0.2);border:1px solid rgba(212,175,55,0.6);color:#FFE28A;border-radius:7px;padding:4px 10px;font-size:0.72rem;font-weight:700;cursor:pointer;">Open Full Glossary →</button>
      </div>
      <button type="button" class="mtip-close" id="mtip-close-btn" aria-label="Close">×</button>
    </div>
  `;
  sheet.classList.add("show");
  const cb = document.getElementById("mtip-close-btn");
  if (cb) cb.addEventListener("click", hideMobileTip);
  const og = document.getElementById("mtip-open-glossary");
  if (og) og.addEventListener("click", () => {{
    hideMobileTip();
    STATE.tab = "glossary";
    STATE.glossarySearch = item.term;
    renderAll();
  }});
}}

function hideMobileTip() {{
  const sheet = document.getElementById("mobile-tip-sheet");
  if (sheet) sheet.classList.remove("show");
}}

function annotateGlossaryTerms(root) {{
  if (!root || !GLOSSARY_MAP.size) return;
  const selectors = [
    ".pos-tag",
    ".depth-pos",
    ".prac-dnp",
    ".prac-lp",
    ".prac-fp",
    ".clinch-tag",
    ".status-pill",
    ".role-tag",
    ".depth-form-btn",
    "thead th",
    "thead th button.sort-btn",
    ".spot-box-label",
    ".sf-fut-k",
    ".bk-odds span",
    "[data-term]"
  ].join(",");
  root.querySelectorAll(selectors).forEach(el => {{
    if (el.dataset.termBound) return;
    const explicit = el.getAttribute("data-term");
    const isOdds = el.closest(".bk-odds") !== null;
    const txt = explicit || el.textContent || "";
    const item = lookupGlossary(txt, isOdds ? "odds" : "");
    if (!item) return;
    el.setAttribute("data-term", item.term);
    el.dataset.termBound = "1";
    el.classList.add("has-tip");
    if (!el.getAttribute("aria-label") && !el.closest("button")) {{
      el.setAttribute("aria-label", `${{item.term}}: ${{item.full}}`);
    }}
  }});
}}

function initGlossaryTooltips() {{
  document.addEventListener("pointerover", (e) => {{
    if (isMobileLayout() && e.pointerType === "touch") return;
    const target = e.target && e.target.closest ? e.target.closest("[data-term]") : null;
    if (!target) return;
    const item = lookupGlossary(target.getAttribute("data-term"));
    if (item) showTermTooltip(target, item, e.clientX, e.clientY);
  }});
  document.addEventListener("pointermove", (e) => {{
    if (!_ttActiveEl) return;
    positionTermTooltip(_ttActiveEl, e.clientX, e.clientY);
  }});
  document.addEventListener("pointerout", (e) => {{
    if (!_ttActiveEl) return;
    const rel = e.relatedTarget;
    if (rel && _ttActiveEl.contains(rel)) return;
    const target = e.target && e.target.closest ? e.target.closest("[data-term]") : null;
    if (target === _ttActiveEl) hideTermTooltip();
  }});
  document.addEventListener("scroll", hideTermTooltip, true);
  document.addEventListener("click", (e) => {{
    const tipEl = e.target && e.target.closest ? e.target.closest("[data-term]") : null;
    const sheet = document.getElementById("mobile-tip-sheet");
    if (sheet && sheet.contains(e.target)) return;
    if (!isMobileLayout()) return;
    if (tipEl && !tipEl.closest("button, a")) {{
      const item = lookupGlossary(tipEl.getAttribute("data-term"));
      if (item) {{
        e.stopPropagation();
        showMobileTip(item);
        return;
      }}
    }}
    hideMobileTip();
  }});
  const panel = document.getElementById("panel-root");
  if (panel && typeof MutationObserver !== "undefined") {{
    let rafId = 0;
    const obs = new MutationObserver(() => {{
      if (rafId) cancelAnimationFrame(rafId);
      rafId = requestAnimationFrame(() => annotateGlossaryTerms(panel));
    }});
    obs.observe(panel, {{ childList: true, subtree: true }});
  }}
}}

function renderHeader() {{
  const t = ROSTER_DATA.team;
  const m = ROSTER_DATA.meta;
  const v = ROSTER_DATA.verification;
  const parts = isMobileLayout()
    ? [
        `<span class="gold-pill" style="padding:1px 7px;font-size:0.68rem;">Wk ${{esc(PO.current_week || "")}}</span>`,
        t.record ? `<strong>${{esc(t.record)}}</strong>` : "",
        t.standing ? `<span>${{esc(t.standing)}}</span>` : ""
      ].filter(Boolean)
    : [
        `<span class="gold-pill">${{esc(t.season_year)}} ${{esc(t.season_phase)}} · Wk ${{esc(PO.current_week || "")}}</span>`,
        t.record ? `<strong>${{esc(t.record)}}</strong>` : "",
        t.standing ? `<span>${{esc(t.standing)}}</span>` : "",
        t.head_coach ? `<span>HC: ${{esc(t.head_coach)}}</span>` : ""
      ].filter(Boolean);
  document.getElementById("hero-sub").innerHTML = parts.join(" · ");

  const badge = document.getElementById("verify-badge");
  if (v.status === "VERIFIED_MATCH") {{
    badge.textContent = `✓ ${{v.niners_active_count}}/53 Active Names Verified (49ers.com + NFL.com)`;
  }} else if (v.status === "MINOR_DIFF") {{
    badge.textContent = `! 49ers.com: ${{v.niners_active_count}} · NFL.com: ${{v.nfl_active_count}}`;
  }} else {{
    badge.textContent = `49ers.com Active: ${{v.niners_active_count}}`;
  }}

  const rosterChg = m.last_roster_changed_pt || m.last_changed_pt;
  document.getElementById("hero-timestamps").innerHTML =
    `Rev ${{esc(m.revision)}} · Dashboard Updated: <strong>${{esc(m.last_changed_pt)}}</strong><br>` +
    `Roster Changed: ${{esc(rosterChg)}} · Verified: ${{esc(m.last_checked_pt)}}`;

  document.getElementById("footer-meta").textContent =
    `Rev ${{m.revision}} · Fingerprint ${{m.fingerprint}} · Auto-checked every 2 hours`;
}}

function renderKPIs() {{
  const act = ROSTER_DATA.active;
  const off = act.filter(p => p.unit === "Offense").length;
  const def = act.filter(p => p.unit === "Defense").length;
  const st = act.filter(p => p.unit === "Special Teams").length;
  const ir = ROSTER_DATA.injured_reserve.length;
  const othList = ROSTER_DATA.reserve_other || [];
  const oth = othList.length;
  const othLbl = oth > 0 && othList.every(p => (p.roster_list || "").includes("PUP")) ? "PUP" : "PUP/Other";
  const ps = ROSTER_DATA.practice_squad.length;
  const injList = ROSTER_DATA.injury_report.players || [];
  let outCnt = 0, dCnt = 0, qCnt = 0;
  injList.forEach(ip => {{
    const entry = ROSTER_ENTRY_BY_NORM.get(normNameJs(ip.name));
    const gs = ip.game_status || (entry && entry.p ? entry.p.game_status : "");
    if (gs === "Out") outCnt++;
    else if (gs === "Doubtful") dCnt++;
    else if (gs === "Questionable") qCnt++;
  }});
  const injSubParts = [];
  if (outCnt) injSubParts.push(`${{outCnt}} Out`);
  if (dCnt) injSubParts.push(`${{dCnt}} Doubtful`);
  if (qCnt) injSubParts.push(`${{qCnt}} Questionable`);

  const sfTeam = ((PO.conferences && PO.conferences.NFC) || []).find(x => x.abbr === "SF");
  const nextSf = ((PO.betting && PO.betting.sf_upcoming) || [])[0];
  const projSb = PO.brackets && PO.brackets.projected && PO.brackets.projected.super_bowl;

  const cards = [
    {{
      tab: "depth", cls: "primary",
      label: "Depth Chart",
      val: "11 Off · 11 Def",
      sub: `${{act.length}}/53 Active · ${{off}} Off · ${{def}} Def · ${{st}} ST`
    }},
    {{
      tab: "injuries", cls: "",
      label: "Weekly Injury Report",
      val: `${{injList.length}} Listed`,
      sub: injSubParts.length ? injSubParts.join(" · ") : "Official practice report"
    }},
    {{
      tab: "reserve", cls: "",
      label: "Reserve & Practice Squad",
      val: `${{ir + oth}} Res · ${{ps}} PS`,
      sub: `${{ir}} IR · ${{oth}} ${{othLbl}} · ${{ps}} Practice Squad`
    }},
    {{
      tab: "scenarios", cls: "gold-border",
      label: "NFC #1 Seed Odds",
      val: sfTeam ? `${{sfTeam.seed1_prob}}%` : "—",
      sub: sfTeam ? `#${{sfTeam.current_seed}} (${{sfTeam.record}}) · Magic #${{(PO.sf_scenarios || {{}}).magic_number ?? "—"}} · View Scenarios` : "NFC & AFC Standings"
    }},
    {{
      tab: "betting", cls: "",
      label: nextSf ? `Next: ${{nextSf.short_name}}` : "Betting & Odds",
      val: nextSf ? `${{nextSf.spread_details || nextSf.fpi_spread_str}}` : "Live Lines",
      sub: nextSf ? `O/U ${{nextSf.over_under ?? "—"}} · ${{nextSf.kickoff_pt}}` : "Spreads, O/U & Futures"
    }},
    {{
      tab: "bracket", cls: "gold-border",
      label: "Super Bowl LXI Pick",
      val: sfTeam && sfTeam.sb_odds ? `${{projSb ? projSb.winner : "SF"}} (${{sfTeam.sb_odds}})` : "Bracket",
      sub: projSb ? `Proj: ${{projSb.home}} ${{projSb.proj_home_score}}–${{projSb.proj_away_score}} ${{projSb.away}} · FPI ${{sfTeam ? sfTeam.fpi_win_sb : ""}}%` : "Full Playoff Bracket"
    }}
  ];

  const root = document.getElementById("kpi-grid");
  root.innerHTML = cards.map(c => `
    <button type="button" class="kpi-card ${{c.cls}}" data-jump-tab="${{c.tab}}">
      <div class="kpi-label">${{esc(c.label)}}</div>
      <div class="kpi-val">${{esc(c.val)}}</div>
      <div class="kpi-sub">${{esc(c.sub)}}</div>
    </button>
  `).join("");
  root.querySelectorAll("[data-jump-tab]").forEach(btn => {{
    btn.addEventListener("click", () => {{
      STATE.tab = btn.getAttribute("data-jump-tab");
      renderAll();
    }});
  }});
}}

function getNavGroups() {{
  const sfGamesCnt = ((PO.betting && PO.betting.sf_upcoming) || []).length;
  const oppObj = ROSTER_DATA.next_opponent;
  const chalUpCnt = (PO.challenger_games || []).filter(g => !g.completed).length;
  const newsObj = ROSTER_DATA.news || {{ items: [], provisional_alerts: [] }};
  const newsCnt = (newsObj.items || []).length;
  const provCnt = (newsObj.provisional_alerts || []).length;
  return [
    {{
      id: "roster",
      label: "49ers Roster",
      accent: false,
      tabs: [
        {{ id: "active", label: "Active 53", short: "Active 53", count: ROSTER_DATA.active.length }},
        {{ id: "depth", label: "Depth Chart", short: "Depth", count: (ROSTER_DATA.depth_chart || []).length }},
        {{ id: "reserve", label: "IR & PUP", short: "IR & PUP", count: ROSTER_DATA.injured_reserve.length + ROSTER_DATA.reserve_other.length }},
        {{ id: "ps", label: "Practice Squad", short: "PS", count: ROSTER_DATA.practice_squad.length }},
        {{ id: "injuries", label: "Injury Report", short: "Injuries", count: (ROSTER_DATA.injury_report.players || []).length }},
        {{ id: "transactions", label: "Transactions", short: "Tx", count: (ROSTER_DATA.transactions || []).length }}
      ]
    }},
    {{
      id: "games",
      label: "49ers Games & News",
      accent: true,
      tabs: [
        {{ id: "betting", label: "Remaining Games", short: "Remaining", badge: `${{sfGamesCnt}} Left` }},
        {{ id: "opponent", label: "Next Opponent", short: oppObj ? `Next ${{(oppObj.tab_badge || "")}}` : "Opponent", badge: oppObj ? oppObj.tab_badge : "TBD" }},
        {{ id: "news", label: "49ers News", short: "News", count: provCnt ? `${{newsCnt}} · *${{provCnt}}` : newsCnt }}
      ]
    }},
    {{
      id: "playoffs",
      label: "Playoffs & Super Bowl",
      accent: false,
      tabs: [
        {{ id: "playoffs", label: "NFC & AFC Seeding", short: "Seeding", badge: "#1 Seed %" }},
        {{ id: "scenarios", label: "#1 Seed Scenarios", short: "#1 Scenarios", badge: "Wk 16–18" }},
        {{ id: "challengers", label: "Challenger Games", short: "Challengers", badge: `${{chalUpCnt}} Left` }},
        {{ id: "bracket", label: "Playoff Bracket", short: "Bracket", badge: "SB LXI" }}
      ]
    }},
    {{
      id: "ref",
      label: "Reference",
      accent: false,
      tabs: [
        {{ id: "glossary", label: "Glossary", short: "Glossary", count: (GLOSSARY_ITEMS || []).length }}
      ]
    }}
  ];
}}

function renderTabs() {{
  const groups = getNavGroups();
  const bar = document.getElementById("tab-bar");
  bar.innerHTML = groups.map(grp => `
    <div class="tab-group">
      <div class="tab-group-label ${{grp.accent ? "accent" : ""}}">${{esc(grp.label)}}</div>
      <div class="tab-group-btns">
        ${{grp.tabs.map(t => `
          <button type="button" class="tab-btn ${{STATE.tab === t.id ? "active" : ""}}" data-tab="${{t.id}}">
            ${{esc(t.label)}}
            ${{t.badge ? `<span class="tab-new">${{esc(t.badge)}}</span>` : `<span class="tab-count">${{t.count}}</span>`}}
          </button>
        `).join("")}}
      </div>
    </div>
  `).join("");
  bar.querySelectorAll("[data-tab]").forEach(btn => {{
    btn.addEventListener("click", () => {{
      STATE.tab = btn.getAttribute("data-tab");
      renderAll();
    }});
  }});
  const glBtn = document.getElementById("glossary-quick-btn");
  if (glBtn) {{
    glBtn.style.background = STATE.tab === "glossary" ? "var(--gold)" : "";
    glBtn.style.color = STATE.tab === "glossary" ? "#1A1404" : "";
  }}
  renderMobileNav(groups);
}}

function renderMobileNav(groups) {{
  const subBar = document.getElementById("mobile-sub-bar");
  const bottomNav = document.getElementById("mobile-bottom-nav");
  if (!subBar || !bottomNav) return;

  // Determine which group owns the active tab
  const activeGrp = groups.find(g => g.tabs.some(t => t.id === STATE.tab)) || groups[0];
  subBar.innerHTML = activeGrp.tabs.map(t => `
    <button type="button" class="mobile-sub-pill ${{STATE.tab === t.id ? "active" : ""}}" data-mtab="${{t.id}}">
      ${{esc(t.short || t.label)}}
      ${{t.badge ? `<span class="tab-new">${{esc(t.badge)}}</span>` : `<span class="tab-count">${{t.count}}</span>`}}
    </button>
  `).join("");
  subBar.querySelectorAll("[data-mtab]").forEach(btn => {{
    btn.addEventListener("click", () => {{
      STATE.tab = btn.getAttribute("data-mtab");
      renderAll();
    }});
  }});

  const isDepth = STATE.tab === "depth";
  const isRoster = ["active", "reserve", "ps", "injuries", "transactions"].includes(STATE.tab);
  const isGames = ["betting", "opponent", "news"].includes(STATE.tab);
  const isPlayoffs = ["playoffs", "scenarios", "challengers", "bracket"].includes(STATE.tab);
  const isMore = STATE.tab === "glossary";

  bottomNav.innerHTML = `
    <button type="button" class="mb-nav-btn ${{isDepth ? "active" : ""}}" data-bnav="depth">
      <svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2"><rect x="3" y="4" width="18" height="16" rx="2"/><line x1="3" y1="10" x2="21" y2="10"/><circle cx="12" cy="15" r="2"/></svg>
      <span>Depth</span>
    </button>
    <button type="button" class="mb-nav-btn ${{isRoster ? "active" : ""}}" data-bnav="active">
      <svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2"><path d="M17 21v-2a4 4 0 0 0-4-4H5a4 4 0 0 0-4 4v2"/><circle cx="9" cy="7" r="4"/><path d="M23 21v-2a4 4 0 0 0-3-3.87"/><path d="M16 3.13a4 4 0 0 1 0 7.75"/></svg>
      <span>Roster</span>
    </button>
    <button type="button" class="mb-nav-btn ${{isGames ? "active" : ""}}" data-bnav="betting">
      <svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2"><rect x="3" y="4" width="18" height="18" rx="2"/><line x1="16" y1="2" x2="16" y2="6"/><line x1="8" y1="2" x2="8" y2="6"/><line x1="3" y1="10" x2="21" y2="10"/></svg>
      <span>Games</span>
    </button>
    <button type="button" class="mb-nav-btn ${{isPlayoffs ? "active" : ""}}" data-bnav="playoffs">
      <svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2"><path d="M8 21h8M12 17v4M7 4h10v5a5 5 0 0 1-10 0V4z"/><path d="M7 6H4v2a3 3 0 0 0 3 3M17 6h3v2a3 3 0 0 1-3 3"/></svg>
      <span>Playoffs</span>
    </button>
    <button type="button" class="mb-nav-btn ${{isMore ? "active" : ""}}" id="mb-more-btn">
      <svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2"><line x1="3" y1="6" x2="21" y2="6"/><line x1="3" y1="12" x2="21" y2="12"/><line x1="3" y1="18" x2="21" y2="18"/></svg>
      <span>More</span>
    </button>
  `;
  bottomNav.querySelectorAll("[data-bnav]").forEach(btn => {{
    btn.addEventListener("click", () => {{
      STATE.tab = btn.getAttribute("data-bnav");
      renderAll();
      window.scrollTo({{ top: 0, behavior: "smooth" }});
    }});
  }});
  const mbMore = document.getElementById("mb-more-btn");
  if (mbMore) mbMore.addEventListener("click", openMobileDrawer);
}}

function openMobileDrawer() {{
  const back = document.getElementById("mobile-drawer-backdrop");
  const drawer = document.getElementById("mobile-drawer");
  if (!back || !drawer) return;
  const groups = getNavGroups();
  const m = ROSTER_DATA.meta;
  const v = ROSTER_DATA.verification;
  drawer.innerHTML = `
    <div class="drawer-head">
      <div>
        <div style="font-weight:800;font-size:1rem;">49ers Center — All Sections</div>
        <div style="font-size:0.72rem;color:var(--text-muted);">Rev ${{esc(m.revision)}} · ✓ ${{v.niners_active_count}}/53 Verified · ${{esc(m.last_checked_pt)}}</div>
      </div>
      <button type="button" class="dlg-close" id="drawer-close-btn" style="background:var(--surface-2);color:var(--text);" aria-label="Close">×</button>
    </div>
    ${{groups.map(grp => `
      <div class="drawer-group">
        <div class="drawer-group-title">${{esc(grp.label)}}</div>
        <div class="drawer-grid">
          ${{grp.tabs.map(t => `
            <button type="button" class="drawer-item ${{STATE.tab === t.id ? "active" : ""}}" data-dtab="${{t.id}}">
              <span>${{esc(t.label)}}</span>
              ${{t.badge ? `<span class="tab-new">${{esc(t.badge)}}</span>` : `<span class="tab-count">${{t.count}}</span>`}}
            </button>
          `).join("")}}
        </div>
      </div>
    `).join("")}}
    <div style="display:grid;grid-template-columns:1fr 1fr;gap:8px;padding-top:10px;border-top:1px solid var(--border);">
      <button type="button" class="pill active" id="drawer-to-desktop" style="justify-content:center;padding:9px;">Switch to Desktop View</button>
      <button type="button" class="pill" id="drawer-theme-btn" style="justify-content:center;padding:9px;">Toggle Dark / Light</button>
    </div>
  `;
  back.classList.add("open");
  back.setAttribute("aria-hidden", "false");
  drawer.querySelectorAll("[data-dtab]").forEach(btn => {{
    btn.addEventListener("click", () => {{
      STATE.tab = btn.getAttribute("data-dtab");
      closeMobileDrawer();
      renderAll();
      window.scrollTo({{ top: 0, behavior: "smooth" }});
    }});
  }});
  const dc = document.getElementById("drawer-close-btn");
  if (dc) dc.addEventListener("click", closeMobileDrawer);
  const dd = document.getElementById("drawer-to-desktop");
  if (dd) dd.addEventListener("click", () => setLayout("desktop", true));
  const dt = document.getElementById("drawer-theme-btn");
  if (dt) dt.addEventListener("click", () => {{
    document.getElementById("theme-toggle").click();
  }});
}}

function closeMobileDrawer() {{
  const back = document.getElementById("mobile-drawer-backdrop");
  if (!back) return;
  back.classList.remove("open");
  back.setAttribute("aria-hidden", "true");
}}

/* ===================== TAB: NFL & ROSTER GLOSSARY ===================== */
function renderGlossaryPanel() {{
  const items = GLOSSARY_ITEMS || [];
  const cats = ["All", "Offense", "Defense", "Special Teams", "Formations", "Roster & Injuries", "Playoffs & Betting"];
  const q = STATE.glossarySearch.trim().toLowerCase();
  const filtered = items.filter(it => {{
    if (STATE.glossaryCat !== "All" && it.cat !== STATE.glossaryCat) return false;
    if (!q) return true;
    return (
      it.term.toLowerCase().includes(q) ||
      it.full.toLowerCase().includes(q) ||
      it.desc.toLowerCase().includes(q) ||
      it.cat.toLowerCase().includes(q) ||
      (it.aliases || []).some(a => a.toLowerCase().includes(q))
    );
  }});

  const root = document.getElementById("panel-root");
  root.innerHTML = `
    <div class="sf-futures-bar">
      <div style="display:flex;align-items:center;gap:10px;">
        ${{teamLogo("SF", "tlogo-lg")}}
        <div>
          <div style="font-weight:800;font-size:1.02rem;">49ers Roster, Football &amp; Playoff Glossary (${{items.length}} Terms)</div>
          <div style="font-size:0.77rem;color:var(--text-muted);">
            ${{isMobileLayout()
              ? "Tip: Tap any dotted-underlined abbreviation, position badge, or status tag anywhere in the app for an instant definition."
              : "Tip: Hover your mouse over any abbreviation, column header, position tag, injury status, or betting term anywhere on this page for an instant definition."}}
          </div>
        </div>
      </div>
    </div>

    <div class="controls-bar">
      <div class="controls-row">
        <div class="pill-group">
          ${{cats.map(c => {{
            const cnt = c === "All" ? items.length : items.filter(x => x.cat === c).length;
            return `<button type="button" class="pill ${{STATE.glossaryCat === c ? "active" : ""}}" data-gcat="${{esc(c)}}">${{esc(c)}} (${{cnt}})</button>`;
          }}).join("")}}
        </div>
        <div class="search-wrap" role="search">
          <input id="glossary-search" class="search-input" type="text" placeholder="Search EXP, FPI, DNP, 21 Pers., Nickel, SOV..." value="${{esc(STATE.glossarySearch)}}">
        </div>
      </div>
      <div style="font-size:0.75rem;color:var(--text-muted);font-weight:600;">Showing ${{filtered.length}} of ${{items.length}} terms</div>
    </div>

    ${{filtered.length ? `
      <div class="glossary-grid">
        ${{filtered.map(it => `
          <article class="glossary-card">
            <div class="glossary-card-head">
              <span class="glossary-badge">${{esc(it.term)}}</span>
              <span class="glossary-cat">${{esc(it.cat)}}</span>
            </div>
            <div class="glossary-full">${{esc(it.full)}}</div>
            <div class="glossary-desc">${{esc(it.desc)}}</div>
          </article>
        `).join("")}}
      </div>
    ` : `<div class="table-card"><div class="empty-state">No glossary terms match "${{esc(STATE.glossarySearch)}}".</div></div>`}}
  `;

  root.querySelectorAll("[data-gcat]").forEach(btn => btn.addEventListener("click", () => {{
    STATE.glossaryCat = btn.getAttribute("data-gcat");
    renderGlossaryPanel();
  }}));
  const inp = document.getElementById("glossary-search");
  if (inp) {{
    inp.addEventListener("input", () => {{
      const pos = inp.selectionStart;
      STATE.glossarySearch = inp.value;
      renderGlossaryPanel();
      const inp2 = document.getElementById("glossary-search");
      if (inp2) {{ inp2.focus(); inp2.setSelectionRange(pos, pos); }}
    }});
  }}
}}

/* ===================== TAB 1: ACTIVE 53 ROSTER ===================== */
function provisionalBannerHtml() {{
  const alerts = (ROSTER_DATA.news && ROSTER_DATA.news.provisional_alerts) || [];
  if (!alerts.length) return "";
  return `
    <div class="prov-banner">
      <div class="prov-banner-title">
        <span>* Provisional Breaking-News Updates (${{alerts.length}})</span>
        <span style="font-weight:600;font-size:0.78rem;color:var(--text);">Reported by beat writers/insiders — not yet updated on official 49ers.com / NFL.com tables.</span>
      </div>
      ${{alerts.map(a => `
        <div style="margin-top:5px;">
          <span class="status-pill status-prov" style="margin-right:6px;">${{esc(a.badge)}}</span>
          <strong>#${{esc(a.jersey || "—")}} ${{esc(a.player)}} (${{esc(a.pos)}})</strong> — ${{esc(a.action)}} per <em>${{esc(a.source)}}</em> (${{esc(a.published_pt)}})
          ${{a.url ? ` · <a class="news-link" href="${{esc(a.url)}}" target="_blank" rel="noopener noreferrer">Source →</a>` : ""}}
        </div>
      `).join("")}}
    </div>
  `;
}}

function statusBadgeHtml(p) {{
  const rlist = (p.roster_list || "Active").trim();
  const isNonActive = rlist !== "Active";
  let listPill = "";
  if (isNonActive) {{
    const rlLow = rlist.toLowerCase();
    if (rlLow.includes("practice")) listPill = `<span class="status-pill status-info">PRACTICE SQUAD</span>`;
    else if (rlLow.includes("pup") || rlLow.includes("nfi")) listPill = `<span class="status-pill status-warn">${{esc(rlist.toUpperCase())}}</span>`;
    else listPill = `<span class="status-pill status-out">${{esc(rlist.toUpperCase())}}</span>`;
  }}

  if (p.provisional) {{
    const provPill = `<span class="status-pill status-prov" title="${{esc(p.provisional.note)}}">${{esc(p.provisional.badge)}} PROVISIONAL</span>`;
    return listPill ? `${{listPill}} ${{provPill}}` : provPill;
  }}

  if (isNonActive) {{
    let gsPill = "";
    if (p.game_status === "Out") gsPill = `<span class="status-pill status-out">OUT</span>`;
    else if (p.game_status === "Doubtful") gsPill = `<span class="status-pill status-out">DOUBTFUL</span>`;
    else if (p.game_status === "Questionable") gsPill = `<span class="status-pill status-warn">QUESTIONABLE</span>`;
    return gsPill ? `${{listPill}} ${{gsPill}}` : listPill;
  }}

  if (p.game_status === "Out") return `<span class="status-pill status-out">OUT</span>`;
  if (p.game_status === "Doubtful") return `<span class="status-pill status-out">DOUBTFUL</span>`;
  if (p.game_status === "Questionable") return `<span class="status-pill status-warn">QUESTIONABLE</span>`;
  if (p.injury_detail) {{
    if (p.injury_detail.toLowerCase().startsWith("not injury related")) {{
      return `<span class="status-pill status-ok" title="${{esc(p.injury_detail)}}">ACTIVE · REST</span>`;
    }}
    return `<span class="status-pill status-info" title="${{esc(p.injury_detail)}}">INJ RPT</span>`;
  }}
  return `<span class="status-pill status-ok">ACTIVE</span>`;
}}

function sortPlayers(list) {{
  const k = STATE.sortKey;
  const dir = STATE.sortDir === "asc" ? 1 : -1;
  return [...list].sort((a, b) => {{
    const va = a[k], vb = b[k];
    if (typeof va === "number" && typeof vb === "number") return (va - vb) * dir || a.name.localeCompare(b.name);
    return String(va ?? "").localeCompare(String(vb ?? "")) * dir;
  }});
}}

function renderActivePanel() {{
  const all = ROSTER_DATA.active;
  const units = ["All", "Offense", "Defense", "Special Teams"];
  const unitCounts = {{
    All: all.length,
    Offense: all.filter(p => p.unit === "Offense").length,
    Defense: all.filter(p => p.unit === "Defense").length,
    "Special Teams": all.filter(p => p.unit === "Special Teams").length
  }};
  const posGroupsOrder = ["All", "QB", "RB/FB", "WR", "TE", "OL", "DL", "LB", "DB", "ST"];
  const unitFiltered = STATE.unit === "All" ? all : all.filter(p => p.unit === STATE.unit);

  const q = STATE.search.trim().toLowerCase();
  let filtered = unitFiltered.filter(p => {{
    if (STATE.posGroup !== "All" && p.pos_group !== STATE.posGroup) return false;
    if (!q) return true;
    return (
      p.name.toLowerCase().includes(q) || String(p.jersey).toLowerCase().includes(q) ||
      p.pos.toLowerCase().includes(q) || p.pos_official.toLowerCase().includes(q) ||
      p.college.toLowerCase().includes(q) || (p.depth_slot || "").toLowerCase().includes(q)
    );
  }});
  filtered = sortPlayers(filtered);

  const posChipsHtml = posGroupsOrder.map(pg => {{
    const cnt = pg === "All" ? unitFiltered.length : unitFiltered.filter(p => p.pos_group === pg).length;
    if (pg !== "All" && cnt === 0) return "";
    return `<button type="button" class="pill pos-pill ${{STATE.posGroup === pg ? "active" : ""}}" data-pg="${{pg}}">${{pg}} (${{cnt}})</button>`;
  }}).join("");

  const sortArrow = (key) => STATE.sortKey === key ? (STATE.sortDir === "asc" ? " ▲" : " ▼") : "";

  let bodyHtml = "";
  if (filtered.length === 0) {{
    bodyHtml = `<div class="table-card"><div class="empty-state">No active players match your current filter.</div></div>`;
  }} else if (isMobileLayout() && STATE.viewMode === "table") {{
    bodyHtml = `<div class="m-card-list">` + filtered.map(p => `
      <article class="m-player-card">
        <div class="m-card-top">
          <div class="m-card-left">
            <span class="jersey-badge">${{esc(p.jersey || "—")}}</span>
            <div style="min-width:0;">
              <button type="button" class="player-btn" style="font-size:0.92rem;" data-player-key="${{esc("active:" + p.name)}}">${{esc(p.name)}}</button>
              <div style="display:flex;align-items:center;gap:5px;flex-wrap:wrap;margin-top:2px;">
                <span class="pos-tag">${{esc(p.pos)}}</span>
                <span class="unit-tag">${{esc(p.unit)}}</span>
                ${{p.depth_slot ? `<span class="role-tag ${{p.is_starter ? "starter" : ""}}">${{p.is_starter ? "★ " : ""}}${{esc(p.depth_slot)}}</span>` : ""}}
              </div>
            </div>
          </div>
          <div style="flex-shrink:0;">${{statusBadgeHtml(p)}}</div>
        </div>
        <div class="m-card-meta">
          <span><strong data-term="HT" class="inline-tip">HT</strong> ${{esc(p.height)}}</span>
          <span><strong data-term="WT" class="inline-tip">WT</strong> ${{esc(p.weight)}} lb</span>
          <span><strong>Age</strong> ${{esc(p.age)}}</span>
          <span><strong data-term="EXP" class="inline-tip">EXP</strong> ${{esc(p.exp)}}</span>
          <span>${{esc(p.college)}}</span>
        </div>
      </article>
    `).join("") + `</div>`;
  }} else if (STATE.viewMode === "grid") {{
    const groups = ["QB", "RB/FB", "WR", "TE", "OL", "DL", "LB", "DB", "ST"];
    const groupNames = {{
      QB: "Quarterbacks", "RB/FB": "Running Backs & Fullback", WR: "Wide Receivers",
      TE: "Tight Ends", OL: "Offensive Line", DL: "Defensive Line",
      LB: "Linebackers", DB: "Defensive Backs", ST: "Specialists"
    }};
    bodyHtml = `<div class="pos-grid">` + groups.map(g => {{
      const items = filtered.filter(p => p.pos_group === g);
      if (!items.length) return "";
      return `
        <div class="group-card">
          <div class="group-head"><span>${{groupNames[g] || g}}</span><span class="g-cnt">${{items.length}}</span></div>
          <div class="group-list">
            ${{items.map(p => `
              <div class="group-row">
                <div class="group-left">
                  <span class="jersey-badge">${{esc(p.jersey || "—")}}</span>
                  <div>
                    <button type="button" class="player-btn" data-player-key="${{esc("active:" + p.name)}}">${{esc(p.name)}}</button>
                    <div class="group-meta">${{esc(p.pos)}}${{p.depth_slot ? " · " + esc(p.depth_slot) : ""}} · ${{esc(p.height)}}, ${{esc(p.weight)}} lb · Exp ${{esc(p.exp)}}</div>
                  </div>
                </div>
                <div>${{statusBadgeHtml(p)}}</div>
              </div>
            `).join("")}}
          </div>
        </div>
      `;
    }}).join("") + `</div>`;
  }} else {{
    bodyHtml = `
      <div class="table-card"><div class="table-scroll">
        <table>
          <thead><tr>
            <th><button type="button" class="sort-btn" data-sort="jersey_num">#${{sortArrow("jersey_num")}}</button></th>
            <th><button type="button" class="sort-btn" data-sort="name">Player${{sortArrow("name")}}</button></th>
            <th><button type="button" class="sort-btn" data-sort="pos">Pos${{sortArrow("pos")}}</button></th>
            <th><button type="button" class="sort-btn" data-sort="unit">Unit${{sortArrow("unit")}}</button></th>
            <th>Depth</th>
            <th>Status</th>
            <th>HT</th>
            <th><button type="button" class="sort-btn" data-sort="weight_num">WT${{sortArrow("weight_num")}}</button></th>
            <th><button type="button" class="sort-btn" data-sort="age_num">Age${{sortArrow("age_num")}}</button></th>
            <th><button type="button" class="sort-btn" data-sort="exp_num">Exp${{sortArrow("exp_num")}}</button></th>
            <th><button type="button" class="sort-btn" data-sort="college">College${{sortArrow("college")}}</button></th>
          </tr></thead>
          <tbody>
            ${{filtered.map(p => `
              <tr>
                <td class="num"><span class="jersey-badge">${{esc(p.jersey || "—")}}</span></td>
                <td><button type="button" class="player-btn" data-player-key="${{esc("active:" + p.name)}}">${{esc(p.name)}}</button></td>
                <td><span class="pos-tag">${{esc(p.pos)}}</span></td>
                <td><span class="unit-tag">${{esc(p.unit)}}</span></td>
                <td>${{p.depth_slot ? `<span class="role-tag ${{p.is_starter ? "starter" : ""}}">${{p.is_starter ? "★ " : ""}}${{esc(p.depth_slot)}}</span>` : "—"}}</td>
                <td>${{statusBadgeHtml(p)}}</td>
                <td class="num">${{esc(p.height)}}</td>
                <td class="num">${{esc(p.weight)}}</td>
                <td class="num">${{esc(p.age)}}</td>
                <td class="num">${{esc(p.exp)}}</td>
                <td>${{esc(p.college)}}</td>
              </tr>
            `).join("")}}
          </tbody>
        </table>
      </div></div>
    `;
  }}

  const root = document.getElementById("panel-root");
  root.innerHTML = `
    ${{provisionalBannerHtml()}}
    <div class="controls-bar">
      <div class="controls-row">
        <div class="pill-group">
          ${{units.map(u => `<button type="button" class="pill ${{STATE.unit === u ? "active" : ""}}" data-unit="${{u}}">${{u}} (${{unitCounts[u]}})</button>`).join("")}}
        </div>
        <div class="search-wrap" role="search">
          <input id="active-search" class="search-input" type="text" placeholder="Search player, #, pos, college..." value="${{esc(STATE.search)}}">
        </div>
        <div class="view-toggle">
          <button type="button" class="view-btn ${{STATE.viewMode === "table" ? "active" : ""}}" data-view="table">${{isMobileLayout() ? "Cards" : "Table"}}</button>
          <button type="button" class="view-btn ${{STATE.viewMode === "grid" ? "active" : ""}}" data-view="grid">Position Grid</button>
        </div>
      </div>
      <div class="controls-row">
        <div class="pill-group">${{posChipsHtml}}</div>
        <div style="font-size:0.78rem;color:var(--text-muted);font-weight:600;">Showing ${{filtered.length}} of ${{all.length}} active players</div>
      </div>
    </div>
    ${{bodyHtml}}
  `;

  root.querySelectorAll("[data-unit]").forEach(btn => btn.addEventListener("click", () => {{
    STATE.unit = btn.getAttribute("data-unit"); STATE.posGroup = "All"; renderActivePanel();
  }}));
  root.querySelectorAll("[data-pg]").forEach(btn => btn.addEventListener("click", () => {{
    STATE.posGroup = btn.getAttribute("data-pg"); renderActivePanel();
  }}));
  root.querySelectorAll("[data-view]").forEach(btn => btn.addEventListener("click", () => {{
    STATE.viewMode = btn.getAttribute("data-view"); renderActivePanel();
  }}));
  root.querySelectorAll("[data-sort]").forEach(btn => btn.addEventListener("click", () => {{
    const k = btn.getAttribute("data-sort");
    if (STATE.sortKey === k) STATE.sortDir = STATE.sortDir === "asc" ? "desc" : "asc";
    else {{ STATE.sortKey = k; STATE.sortDir = "asc"; }}
    renderActivePanel();
  }}));
  const inp = document.getElementById("active-search");
  if (inp) {{
    inp.addEventListener("input", () => {{
      const pos = inp.selectionStart; STATE.search = inp.value; renderActivePanel();
      const inp2 = document.getElementById("active-search");
      if (inp2) {{ inp2.focus(); inp2.setSelectionRange(pos, pos); }}
    }});
  }}
  bindPlayerButtons(root);
}}

/* ===================== TAB 2: NFC & AFC SEEDING + #1 SEED PROBABILITIES ===================== */
function renderConferenceTable(confName) {{
  const teams = (PO.conferences && PO.conferences[confName]) || [];
  const visible = STATE.showElim ? teams : teams.filter(t => t.clincher !== "e" || t.current_seed <= 7);
  const contenders = teams.filter(t => t.seed1_prob >= 0.1).sort((a, b) => b.seed1_prob - a.seed1_prob);
  const barColors = confName === "NFC"
    ? ["#AA0000", "#1D4ED8", "#0F766E", "#7C3AED", "#D97706"]
    : ["#C8102E", "#FB4F14", "#006778", "#2563EB", "#D97706"];

  const stackedSegs = contenders.map((t, idx) =>
    `<div style="width:${{t.seed1_prob}}%;background:${{barColors[idx % barColors.length]}};" title="${{esc(t.name)}}: ${{t.seed1_prob}}%"></div>`
  ).join("");

  let rowsHtml = "";
  let insertedCutoff = false;
  let insertedElim = false;
  const hasHuntTeams = visible.some(x => x.current_seed > 7 && x.clincher !== "e");
  visible.forEach(t => {{
    if (!insertedCutoff && t.current_seed > 7) {{
      insertedCutoff = true;
      if (hasHuntTeams) {{
        rowsHtml += `<tr class="cutoff-row"><td colspan="12">▲ In Playoffs (Seeds 1–7) · Playoff Cutoff Line · In The Hunt ▼</td></tr>`;
      }} else {{
        insertedElim = true;
        rowsHtml += `<tr class="cutoff-row"><td colspan="12">▲ In Playoffs (Seeds 1–7) · Playoff Cutoff Line · Mathematically Eliminated ▼</td></tr>`;
      }}
    }}
    if (!insertedElim && t.current_seed > 7 && t.clincher === "e") {{
      insertedElim = true;
      rowsHtml += `<tr class="cutoff-row"><td colspan="12">▼ Mathematically Eliminated from Playoffs ▼</td></tr>`;
    }}
    const seedCls = t.current_seed === 1 ? "s1" : (t.current_seed <= 4 ? "divlead" : (t.current_seed <= 7 ? "wc" : ""));
    const clinchHtml = t.clincher
      ? `<span class="clinch-tag ${{t.clincher === "e" ? "elim" : ""}}" title="${{esc(t.clincher_desc)}}">${{esc(t.clincher)}}</span>`
      : "";
    const remHtml = (t.remaining || []).map(r =>
      r.is_live
        ? `<span class="rem-chip" style="border-color:var(--scarlet);background:var(--out-bg);color:var(--out-fg);" title="Game in progress · Win prob: ${{r.win_prob}}%">● LIVE ${{esc(r.opp)}}</span>`
        : `<span class="rem-chip" title="Win prob: ${{r.win_prob}}%">${{esc(r.opp)}}</span>`
    ).join("") || `<span style="color:var(--text-muted);">Done</span>`;
    const diffStr = t.pt_diff > 0 ? `+${{t.pt_diff}}` : String(t.pt_diff);
    const fpiStr = t.fpi > 0 ? `+${{t.fpi.toFixed(1)}}` : t.fpi.toFixed(1);

    rowsHtml += `
      <tr class="${{t.abbr === "SF" ? "sf-highlight" : ""}}">
        <td class="num"><span class="seed-badge ${{seedCls}}">${{t.current_seed <= 7 ? "#" + t.current_seed : t.current_seed}}</span>${{clinchHtml}}</td>
        <td>
          <div class="team-cell">
            ${{teamLogo(t.abbr, "tlogo")}}
            <div>
              <strong>${{esc(t.name)}}</strong>
              <div style="font-size:0.71rem;color:var(--text-muted);">${{esc(t.division)}}</div>
            </div>
          </div>
        </td>
        <td class="num"><strong>${{esc(t.record)}}</strong></td>
        <td class="num">${{esc(t.conf_record)}}</td>
        <td class="num">${{esc(t.div_record)}}</td>
        <td class="num" style="font-weight:700;color:${{t.pt_diff >= 0 ? "var(--ok-fg)" : "var(--out-fg)"}};">${{diffStr}}</td>
        <td class="prob-cell">
          <div class="prob-top"><span>${{t.seed1_prob > 0 ? t.seed1_prob.toFixed(1) + "%" : "—"}}</span></div>
          <div class="prob-track"><div class="prob-fill gold" style="width:${{Math.min(100, t.seed1_prob)}}%;"></div></div>
        </td>
        <td class="prob-cell">
          <div class="prob-top"><span>${{t.win_div_prob > 0 ? t.win_div_prob.toFixed(1) + "%" : "—"}}</span></div>
          <div class="prob-track"><div class="prob-fill info" style="width:${{Math.min(100, t.win_div_prob)}}%;"></div></div>
        </td>
        <td class="prob-cell">
          <div class="prob-top"><span>${{t.make_playoffs_prob.toFixed(1)}}%</span></div>
          <div class="prob-track"><div class="prob-fill ok" style="width:${{Math.min(100, t.make_playoffs_prob)}}%;"></div></div>
        </td>
        <td class="num"><strong>${{fpiStr}}</strong> <span class="unit-tag">(#${{t.fpi_rank}})</span></td>
        <td class="num"><strong>${{esc(t.sb_odds || "—")}}</strong><div class="unit-tag">FPI ${{t.fpi_win_sb}}%</div></td>
        <td>${{remHtml}}</td>
      </tr>
    `;
  }});

  if (isMobileLayout()) {{
    let mCards = "";
    let mCutoff = false;
    let mElim = false;
    const hasHuntM = visible.some(x => x.current_seed > 7 && x.clincher !== "e");
    visible.forEach(t => {{
      if (!mCutoff && t.current_seed > 7) {{
        mCutoff = true;
        const txt = hasHuntM ? "▲ Playoff Cutoff · In The Hunt ▼" : "▲ Playoff Cutoff · Eliminated ▼";
        if (!hasHuntM) mElim = true;
        mCards += `<div style="text-align:center;font-size:0.7rem;font-weight:800;color:var(--scarlet);padding:6px;border-top:2px dashed var(--scarlet);border-bottom:2px dashed var(--scarlet);background:var(--surface-2);border-radius:6px;">${{txt}}</div>`;
      }}
      if (!mElim && t.current_seed > 7 && t.clincher === "e") {{
        mElim = true;
        mCards += `<div style="text-align:center;font-size:0.7rem;font-weight:800;color:var(--text-muted);padding:5px;border-top:1px dashed var(--border);border-bottom:1px dashed var(--border);background:var(--surface-2);border-radius:6px;">▼ Mathematically Eliminated ▼</div>`;
      }}
      const seedCls = t.current_seed === 1 ? "s1" : (t.current_seed <= 4 ? "divlead" : (t.current_seed <= 7 ? "wc" : ""));
      const clinchHtml = t.clincher ? `<span class="clinch-tag ${{t.clincher === "e" ? "elim" : ""}}">${{esc(t.clincher)}}</span>` : "";
      const remHtml = (t.remaining || []).map(r =>
        r.is_live
          ? `<span class="rem-chip" style="border-color:var(--scarlet);background:var(--out-bg);color:var(--out-fg);">● LIVE ${{esc(r.opp)}}</span>`
          : `<span class="rem-chip">${{esc(r.opp)}}</span>`
      ).join("") || `<span class="unit-tag">Done</span>`;
      const diffStr = t.pt_diff > 0 ? `+${{t.pt_diff}}` : String(t.pt_diff);
      const fpiStr = t.fpi > 0 ? `+${{t.fpi.toFixed(1)}}` : t.fpi.toFixed(1);
      mCards += `
        <article class="m-player-card" style="${{t.abbr === "SF" ? "border-left:4px solid var(--scarlet);background:var(--gold-soft);" : ""}}">
          <div class="m-card-top">
            <div class="m-card-left">
              <span class="seed-badge ${{seedCls}}">${{t.current_seed <= 7 ? "#" + t.current_seed : t.current_seed}}</span>${{clinchHtml}}
              ${{teamLogo(t.abbr, "tlogo")}}
              <div>
                <strong style="font-size:0.88rem;">${{esc(t.name)}}</strong>
                <div class="unit-tag">${{esc(t.division)}} · <span data-term="Conf" class="inline-tip">Conf</span> ${{esc(t.conf_record)}} · <span data-term="Div" class="inline-tip">Div</span> ${{esc(t.div_record)}}</div>
              </div>
            </div>
            <div style="text-align:right;flex-shrink:0;">
              <strong style="font-size:0.96rem;">${{esc(t.record)}}</strong>
              <div style="font-size:0.71rem;font-weight:700;color:${{t.pt_diff >= 0 ? "var(--ok-fg)" : "var(--out-fg)"}};">${{diffStr}}</div>
            </div>
          </div>
          <div style="display:grid;grid-template-columns:repeat(4,1fr);gap:5px;font-size:0.72rem;background:var(--surface-2);padding:6px 8px;border-radius:8px;">
            <div><span class="unit-tag inline-tip" data-term="Seed">#1 Seed</span><div style="font-weight:800;">${{t.seed1_prob > 0 ? t.seed1_prob.toFixed(1) + "%" : "—"}}</div></div>
            <div><span class="unit-tag">Playoffs</span><div style="font-weight:800;">${{t.make_playoffs_prob.toFixed(1)}}%</div></div>
            <div><span class="unit-tag inline-tip" data-term="FPI">FPI</span><div style="font-weight:800;">${{fpiStr}}</div></div>
            <div><span class="unit-tag inline-tip" data-term="SB LXI">SB LXI</span><div style="font-weight:800;">${{esc(t.sb_odds || "—")}}</div></div>
          </div>
          <div style="display:flex;align-items:center;gap:5px;flex-wrap:wrap;font-size:0.72rem;">
            <span class="unit-tag">Left:</span> ${{remHtml}}
          </div>
        </article>
      `;
    }});
    return `
      <div class="conf-section">
        <div class="conf-banner ${{confName.toLowerCase()}}" style="padding:10px 12px;">
          <div style="width:100%;">
            <div class="conf-title" style="font-size:0.96rem;margin-bottom:6px;">${{confName}} Standings &amp; #1 Seed Race</div>
            <div class="seed1-chips" style="margin-bottom:6px;">
              ${{contenders.map((t, idx) => `
                <span class="seed1-chip ${{idx === 0 ? "lead" : ""}}" style="font-size:0.72rem;">
                  ${{teamLogo(t.abbr, "tlogo-sm")}} ${{esc(t.abbr)}}: <strong>${{t.seed1_prob.toFixed(1)}}%</strong>
                </span>
              `).join("")}}
            </div>
            <div class="stacked-bar">${{stackedSegs}}</div>
          </div>
        </div>
        <div class="m-card-list">${{mCards}}</div>
      </div>
    `;
  }}

  return `
    <div class="conf-section">
      <div class="conf-banner ${{confName.toLowerCase()}}">
        <div style="width:100%;">
          <div style="display:flex;flex-wrap:wrap;justify-content:space-between;align-items:center;gap:10px;">
            <div class="conf-title">${{confName}} Playoff Picture &amp; #1 Seed Race</div>
            <div class="seed1-chips">
              <span style="font-size:0.75rem;color:var(--text-muted);font-weight:700;">#1 Seed Contenders:</span>
              ${{contenders.map((t, idx) => `
                <span class="seed1-chip ${{idx === 0 ? "lead" : ""}}">
                  <span style="width:8px;height:8px;border-radius:999px;background:${{barColors[idx % barColors.length]}};display:inline-block;"></span>
                  ${{teamLogo(t.abbr, "tlogo-sm")}}
                  ${{esc(t.abbr)}} (${{esc(t.record)}}): <strong>${{t.seed1_prob.toFixed(1)}}%</strong>
                </span>
              `).join("")}}
            </div>
          </div>
          <div class="stacked-bar">${{stackedSegs}}</div>
        </div>
      </div>
      <div class="table-card"><div class="table-scroll">
        <table>
          <thead><tr>
            <th>Seed</th><th>Team</th><th>Record</th><th>Conf</th><th>Div</th><th>Diff</th>
            <th>#1 Seed %</th><th>Win Div %</th><th>Playoffs %</th><th>FPI</th><th>SB LXI</th><th>Remaining</th>
          </tr></thead>
          <tbody>${{rowsHtml}}</tbody>
        </table>
      </div></div>
    </div>
  `;
}}

function renderPlayoffsPanel() {{
  const root = document.getElementById("panel-root");
  const confsToShow = STATE.confView === "Both" ? ["NFC", "AFC"] : [STATE.confView];
  root.innerHTML = `
    <div class="controls-bar">
      <div class="controls-row">
        <div class="pill-group">
          ${{["Both", "NFC", "AFC"].map(c => `<button type="button" class="pill ${{STATE.confView === c ? "active" : ""}}" data-conf="${{c}}">${{c === "Both" ? "Both Conferences (NFC + AFC)" : c + " Only"}}</button>`).join("")}}
        </div>
        <div class="pill-group">
          <button type="button" class="pill ${{STATE.showElim ? "active" : ""}}" id="toggle-elim">${{STATE.showElim ? "Showing All 16 Teams" : "Show Eliminated Teams"}}</button>
        </div>
      </div>
      <div style="font-size:0.76rem;color:var(--text-muted);">
        Legend: <strong>z</strong> = Clinched Division · <strong>x</strong> = Clinched Playoff Berth · <strong>*</strong> = Clinched #1 Seed &amp; Bye · <strong>e</strong> = Eliminated.
        Probabilities from ${{esc(PO.sim_trials || 10000)}}-trial Monte Carlo simulation using NFL H2H, Division, Conference &amp; SOV tiebreakers + live DraftKings odds &amp; ESPN FPI.
      </div>
    </div>
    ${{confsToShow.map(renderConferenceTable).join("")}}
  `;
  root.querySelectorAll("[data-conf]").forEach(btn => btn.addEventListener("click", () => {{
    STATE.confView = btn.getAttribute("data-conf"); renderPlayoffsPanel();
  }}));
  const elBtn = document.getElementById("toggle-elim");
  if (elBtn) elBtn.addEventListener("click", () => {{
    STATE.showElim = !STATE.showElim; renderPlayoffsPanel();
  }});
}}

/* ===================== TAB: 49ERS REMAINING GAMES, VENUE, TV, WEATHER & ODDS ===================== */
function weatherSvg(icon) {{
  if (icon === "clear") return `<svg width="20" height="20" viewBox="0 0 24 24" fill="none" stroke="#D97706" stroke-width="2"><circle cx="12" cy="12" r="5" fill="#FBBF24"/><path d="M12 1v2M12 21v2M4.22 4.22l1.42 1.42M18.36 18.36l1.42 1.42M1 12h2M21 12h2M4.22 19.78l1.42-1.42M18.36 5.64l1.42-1.42"/></svg>`;
  if (icon === "rain" || icon === "storm") return `<svg width="20" height="20" viewBox="0 0 24 24" fill="none" stroke="#2563EB" stroke-width="2"><path d="M18 10h-1.26A8 8 0 1 0 9 20h9a5 5 0 0 0 0-10z" fill="#DBEAFE"/><path d="M8 19v3M12 19v3M16 19v3"/></svg>`;
  if (icon === "snow") return `<svg width="20" height="20" viewBox="0 0 24 24" fill="none" stroke="#0284C7" stroke-width="2"><path d="M18 10h-1.26A8 8 0 1 0 9 20h9a5 5 0 0 0 0-10z"/><circle cx="9" cy="21" r="1"/><circle cx="15" cy="21" r="1"/></svg>`;
  if (icon === "dome") return `<svg width="20" height="20" viewBox="0 0 24 24" fill="none" stroke="#B3995D" stroke-width="2"><path d="M3 16c0-5.5 4-10 9-10s9 4.5 9 10H3z" fill="#FAF6EC"/><path d="M2 19h20"/></svg>`;
  return `<svg width="20" height="20" viewBox="0 0 24 24" fill="none" stroke="#64748B" stroke-width="2"><path d="M18 10h-1.26A8 8 0 1 0 9 20h9a5 5 0 0 0 0-10z" fill="#E2E8F0"/></svg>`;
}}

function renderBettingPanel() {{
  const bet = PO.betting || {{}};
  const sfGames = bet.sf_upcoming || [];
  const fut = bet.sf_futures || {{}};
  const root = document.getElementById("panel-root");

  const futuresStrip = `
    <div class="sf-futures-bar">
      <div style="display:flex;align-items:center;gap:10px;">
        ${{teamLogo("SF", "tlogo-lg")}}
        <div>
          <div style="font-weight:800;font-size:1rem;">San Francisco 49ers — Remaining Schedule, Game Odds &amp; Forecast</div>
          <div style="font-size:0.76rem;color:var(--text-muted);">Live DraftKings lines, ESPN FPI projections, TV/streaming channels, stadium info &amp; kickoff weather · ${{sfGames.length}} regular-season game(s) remaining</div>
        </div>
      </div>
      <div class="sf-fut-metrics">
        <div class="sf-fut-item"><span class="sf-fut-k">SB LXI Odds</span><span class="sf-fut-v">${{esc(fut.super_bowl_odds || "—")}} <span class="unit-tag">(FPI ${{fut.super_bowl_fpi_prob ?? "—"}}%)</span></span></div>
        <div class="sf-fut-item"><span class="sf-fut-k">NFC Champ</span><span class="sf-fut-v">${{esc(fut.nfc_odds || "—")}} <span class="unit-tag">(FPI ${{fut.nfc_fpi_prob ?? "—"}}%)</span></span></div>
        <div class="sf-fut-item"><span class="sf-fut-k">NFC #1 Seed</span><span class="sf-fut-v">${{fut.seed1_prob != null ? fut.seed1_prob + "%" : "—"}}</span></div>
        <div class="sf-fut-item"><span class="sf-fut-k">ESPN FPI</span><span class="sf-fut-v">#${{esc(fut.fpi_rank || "1")}} (+${{esc(fut.fpi || "—")}}) <span class="unit-tag">#${{esc(fut.off_eff_rank || "-")}} OFF / #${{esc(fut.def_eff_rank || "-")}} DEF</span></span></div>
      </div>
    </div>
  `;

  if (!sfGames.length) {{
    root.innerHTML = futuresStrip + `<div class="table-card"><div class="empty-state">No upcoming 49ers regular-season games remain. Check the Playoff Bracket tab for postseason matchups!</div></div>`;
    return;
  }}

  const cardsHtml = sfGames.map((g, idx) => {{
    const isHome = g.home === "SF";
    const sfMl = isHome ? g.home_ml : g.away_ml;
    const oppMl = isHome ? g.away_ml : g.home_ml;
    const opp = isHome ? g.away : g.home;
    const sfMkt = isHome ? g.market_home_prob : g.market_away_prob;
    const oppMkt = isHome ? g.market_away_prob : g.market_home_prob;
    const sfEspn = isHome ? g.espn_home_prob : g.espn_away_prob;
    const oppEspn = isHome ? g.espn_away_prob : g.espn_home_prob;
    const sfModel = sfMkt ?? (isHome ? g.model_home_prob : g.model_away_prob);
    const oppModel = oppMkt ?? (isHome ? g.model_away_prob : g.model_home_prob);
    const sfProj = isHome ? g.proj_home_pts : g.proj_away_pts;
    const oppProj = isHome ? g.proj_away_pts : g.proj_home_pts;
    const hasBookOdds = Boolean(g.spread_details);
    const openSpreadTxt = g.home_spread_open ? `${{g.home}} ${{g.home_spread_open}}` : "—";
    const sfJuice = isHome ? g.home_spread_odds : g.away_spread_odds;
    const oppJuice = isHome ? g.away_spread_odds : g.home_spread_odds;

    const v = g.venue || {{}};
    const ch = g.channels || {{ tv: [], streaming: [], display: g.broadcast || "TBD" }};
    const wx = g.weather || {{ roof: v.roof || "Outdoor", summary: "Forecast pending", icon: "cloudy" }};

    const tvHtml = (ch.tv && ch.tv.length)
      ? ch.tv.map(t => `<span class="tv-badge">${{esc(t)}}</span>`).join("") +
        (ch.streaming && ch.streaming.length ? `<div class="spot-box-sub" style="margin-top:4px;">Stream: ${{esc(ch.streaming.join(", "))}}</div>` : "")
      : `<div style="font-weight:700;font-size:0.88rem;">TBD</div><div class="spot-box-sub">${{esc(ch.display)}}</div>`;

    const wxMain = wx.is_retractable
      ? `${{esc(wx.roof)}} (Status TBD; est. ~70°F if closed)`
      : (wx.is_indoor
        ? `${{esc(wx.roof)}} (Est. ~70°F Inside)`
        : (wx.available && wx.temp_f != null ? `${{wx.temp_f}}°F · ${{esc(wx.condition)}}` : `${{esc(wx.roof)}} · Pending`));
    const wxSubParts = [];
    if (wx.is_retractable) {{
      if (wx.available && wx.temp_f != null) wxSubParts.push(`Outside: ${{wx.temp_f}}°F ${{wx.condition}}`);
      wxSubParts.push("Retractable roof — open/closed decided pregame");
    }} else if (wx.is_indoor) {{
      if (wx.available && wx.temp_f != null) wxSubParts.push(`Outside: ${{wx.temp_f}}°F ${{wx.condition}}`);
      else wxSubParts.push("Climate-controlled indoor stadium");
    }} else if (wx.available) {{
      if (wx.feels_like_f != null) wxSubParts.push(`Feels like ${{wx.feels_like_f}}°F`);
      if (wx.precip_pct != null) wxSubParts.push(`${{wx.precip_pct}}% precip`);
      if (wx.wind_mph != null) wxSubParts.push(`Wind ${{wx.wind_mph}} mph${{wx.gust_mph && wx.gust_mph >= wx.wind_mph + 5 ? " (gusts " + wx.gust_mph + ")" : ""}}`);
      if (wx.high_f != null && wx.low_f != null) wxSubParts.push(`Day Hi/Lo ${{wx.high_f}}°/${{wx.low_f}}°`);
    }} else {{
      wxSubParts.push("Detailed hourly forecast unlocks within 14 days");
    }}

    return `
      <article class="sf-game-card ${{idx === 0 ? "next-up" : ""}}">
        <div class="sfg-head">
          <div class="sfg-matchup">
            <span class="status-pill ${{idx === 0 ? "status-out" : "status-info"}}">${{idx === 0 ? "NEXT GAME · " : ""}}WEEK ${{g.week}}</span>
            <span class="status-pill ${{isHome ? "status-ok" : "status-warn"}}">${{isHome ? "HOME" : "AWAY"}}</span>
            <div class="team-cell">
              ${{teamLogo(g.away, "tlogo-lg")}}
              <strong>${{g.away_seed ? "#" + g.away_seed + " " : ""}}${{esc(g.away_name || g.away)}}</strong>
              <span class="unit-tag">(${{esc(g.away_record)}})</span>
            </div>
            <span style="font-weight:800;color:var(--text-muted);">@</span>
            <div class="team-cell">
              ${{teamLogo(g.home, "tlogo-lg")}}
              <strong>${{g.home_seed ? "#" + g.home_seed + " " : ""}}${{esc(g.home_name || g.home)}}</strong>
              <span class="unit-tag">(${{esc(g.home_record)}})</span>
            </div>
          </div>
          <div style="font-weight:800;font-size:0.86rem;">
            ${{g.state === "in" ? `<span class="status-pill status-out">LIVE · ${{esc(g.status_detail)}}</span>` : esc(g.kickoff_pt)}}
          </div>
        </div>

        <div class="sfg-body">
          <!-- Venue, TV Channel, Weather Row -->
          <div class="sfg-info-grid">
            <div class="sfg-info-box">
              <div class="sfg-icon" aria-hidden="true">
                <svg width="18" height="18" viewBox="0 0 24 24" fill="none" stroke="var(--scarlet)" stroke-width="2"><path d="M21 10c0 7-9 13-9 13s-9-6-9-13a9 9 0 0 1 18 0z"/><circle cx="12" cy="10" r="3"/></svg>
              </div>
              <div>
                <div class="spot-box-label">Where They're Playing</div>
                <div style="font-weight:800;font-size:0.9rem;margin-top:2px;">${{esc(v.name || "TBD")}}</div>
                <div class="spot-box-sub">${{esc(v.location || "")}} · <strong>${{esc(v.roof || "Outdoor")}}</strong></div>
              </div>
            </div>

            <div class="sfg-info-box">
              <div class="sfg-icon" aria-hidden="true">
                <svg width="18" height="18" viewBox="0 0 24 24" fill="none" stroke="var(--scarlet)" stroke-width="2"><rect x="2" y="7" width="20" height="14" rx="2"/><polyline points="17 2 12 7 7 2"/></svg>
              </div>
              <div>
                <div class="spot-box-label">How to Watch (TV &amp; Stream)</div>
                <div style="margin-top:3px;">${{tvHtml}}</div>
              </div>
            </div>

            <div class="sfg-info-box">
              <div class="sfg-icon" aria-hidden="true">${{weatherSvg(wx.icon)}}</div>
              <div>
                <div class="spot-box-label">Kickoff Weather Prediction${{wx.source ? " · " + esc(wx.source) : ""}}</div>
                <div style="font-weight:800;font-size:0.9rem;margin-top:2px;">${{wxMain}}</div>
                <div class="spot-box-sub">${{esc(wxSubParts.join(" · "))}}</div>
              </div>
            </div>
          </div>

          <!-- Betting & Odds Grid -->
          <div class="sfg-odds-grid">
            <div class="spot-box">
              <div class="spot-box-label">Point Spread (${{hasBookOdds ? esc(g.provider || "DraftKings") : "FPI Projected"}})</div>
              <div class="spot-box-val">${{esc(g.spread_details || g.fpi_spread_str + "*")}}</div>
              <div class="spot-box-sub">${{hasBookOdds ? `Opened: ${{esc(openSpreadTxt)}} · Juice: SF ${{esc(sfJuice || "-110")}} / ${{esc(opp)}} ${{esc(oppJuice || "-110")}}` : "Sportsbook line not posted yet (FPI model)"}}</div>
            </div>

            <div class="spot-box">
              <div class="spot-box-label">Over / Under (Total)</div>
              <div class="spot-box-val">${{g.over_under != null ? "O/U " + g.over_under : "TBD"}}</div>
              <div class="spot-box-sub">${{g.over_under != null ? `Open: ${{esc(g.ou_open || g.over_under)}} · Over ${{esc(g.over_odds || "-110")}} / Under ${{esc(g.under_odds || "-110")}}` : (sfProj != null && oppProj != null ? `FPI Est. Total: ~${{Math.round((sfProj + oppProj) * 2) / 2}}` : "Pending")}}</div>
            </div>

            <div class="spot-box">
              <div class="spot-box-label">Moneyline &amp; Implied Win %</div>
              <div class="spot-box-val">${{sfMl || oppMl ? `SF ${{esc(sfMl || "—")}} / ${{esc(opp)}} ${{esc(oppMl || "—")}}` : "TBD"}}</div>
              <div class="spot-box-sub">${{sfMkt != null ? `Market No-Vig: <strong>${{sfMkt}}% SF</strong>` : `Model Win Prob: <strong>${{sfModel}}% SF</strong>`}}${{sfEspn != null ? ` · ESPN FPI: <strong>${{sfEspn}}% SF</strong>` : ""}}</div>
            </div>

            <div class="spot-box">
              <div class="spot-box-label">Projected Score &amp; Team Totals</div>
              <div class="spot-box-val">SF ${{esc(sfProj ?? "—")}} – ${{esc(opp)}} ${{esc(oppProj ?? "—")}}</div>
              <div class="spot-box-sub">${{sfProj != null && oppProj != null ? `Implied SF Team Total: <strong>${{sfProj}} pts</strong> · ${{esc(opp)}}: ${{oppProj}} pts` : "Derived from spread & O/U"}}</div>
            </div>
          </div>

          <!-- Visual Win Probability Split Bar -->
          <div>
            <div class="split-bar">
              <div class="split-h" style="width:${{sfModel}}%;"></div>
              <div class="split-a" style="width:${{oppModel}}%;"></div>
            </div>
            <div style="display:flex;justify-content:space-between;font-size:0.75rem;color:var(--text-muted);margin-top:4px;">
              <span><strong style="color:var(--scarlet);">49ers ${{sfModel}}%</strong>${{sfEspn != null ? ` (ESPN FPI: ${{sfEspn}}%)` : ""}}</span>
              <span><strong>Projected Winner: ${{sfModel >= oppModel ? "San Francisco 49ers" : esc(g.opp_name || opp)}}</strong></span>
              <span>${{esc(opp)}} ${{oppModel}}%${{oppEspn != null ? ` (ESPN FPI: ${{oppEspn}}%)` : ""}}</span>
            </div>
          </div>
          ${{idx === 0 && ROSTER_DATA.next_opponent ? `
            <div style="display:flex;justify-content:flex-end;margin-top:2px;">
              <button type="button" class="pill active" id="jump-opp-btn">Scout ${{esc(g.opp_name || opp)}} Depth Chart, Field Lineups &amp; Injuries →</button>
            </div>
          ` : ""}}
        </div>
      </article>
    `;
  }}).join("");

  root.innerHTML = futuresStrip + `<div class="sf-games-stack">${{cardsHtml}}</div>`;
  const oppBtn = document.getElementById("jump-opp-btn");
  if (oppBtn) oppBtn.addEventListener("click", () => {{ STATE.tab = "opponent"; renderAll(); }});
}}

/* ===================== TAB: 49ERS NEWS (BEAT WRITERS & NATIONAL INSIDERS) ===================== */
function renderNewsPanel() {{
  const news = ROSTER_DATA.news || {{ items: [], provisional_alerts: [], sources_monitored: [] }};
  const allItems = news.items || [];
  const alerts = news.provisional_alerts || [];
  const q = STATE.newsSearch.trim().toLowerCase();

  const injuryKw = /\\b(injur\\w*|ruled out|out for|questionable|doubtful|ir|injured reserve|pup|practice|dnp|ankle|knee|achilles|shoulder|elbow|concussion|hamstring|elevat\\w*|sign\\w*|waiv\\w*|releas\\w*|activat\\w*|promot\\w*|roster move)\\b/i;
  let filtered = allItems.filter(it => {{
    if (STATE.newsFilter === "social" && it.kind !== "social") return false;
    if (STATE.newsFilter === "articles" && it.kind !== "article") return false;
    if (STATE.newsFilter === "injury" && !injuryKw.test(it.title + " " + (it.summary || ""))) return false;
    if (!q) return true;
    return (
      (it.title || "").toLowerCase().includes(q) ||
      (it.summary || "").toLowerCase().includes(q) ||
      (it.source || "").toLowerCase().includes(q) ||
      (it.outlet || "").toLowerCase().includes(q)
    );
  }});

  const root = document.getElementById("panel-root");
  root.innerHTML = `
    <div class="sf-futures-bar">
      <div style="display:flex;align-items:center;gap:10px;">
        ${{teamLogo("SF", "tlogo-lg")}}
        <div>
          <div style="font-weight:800;font-size:1.02rem;">49ers Beat Writers &amp; Breaking News Feed</div>
          <div style="font-size:0.76rem;color:var(--text-muted);">
            Strictly filtered to 49ers-relevant reports from Matt Maiocco, Matt Barrows, Jennifer Lee Chan, SF Standard / David Lombardi, Ian Rapoport, NBC Sports Bay Area, ESPN &amp; verified Tier-1 NFL outlets.
          </div>
        </div>
      </div>
      <div>
        ${{alerts.length
          ? `<span class="status-pill status-prov">* ${{alerts.length}} Provisional Roster Alert(s)</span>`
          : `<span class="status-pill status-ok">✓ 0 Unverified Provisional Alerts (Matches 49ers.com)</span>`}}
      </div>
    </div>

    ${{provisionalBannerHtml()}}

    <div class="controls-bar">
      <div class="controls-row">
        <div class="pill-group">
          <button type="button" class="pill ${{STATE.newsFilter === "all" ? "active" : ""}}" data-nf="all">All 49ers News (${{allItems.length}})</button>
          <button type="button" class="pill ${{STATE.newsFilter === "social" ? "active" : ""}}" data-nf="social">Beat Social / Bluesky (${{allItems.filter(x => x.kind === "social").length}})</button>
          <button type="button" class="pill ${{STATE.newsFilter === "articles" ? "active" : ""}}" data-nf="articles">Articles &amp; Scoops (${{allItems.filter(x => x.kind === "article").length}})</button>
          <button type="button" class="pill pos-pill ${{STATE.newsFilter === "injury" ? "active" : ""}}" data-nf="injury">Injury &amp; Roster Moves</button>
        </div>
        <div class="search-wrap" role="search">
          <input id="news-search" class="search-input" type="text" placeholder="Search player, Maiocco, Lombardi, Barrows..." value="${{esc(STATE.newsSearch)}}">
        </div>
      </div>
      <div style="font-size:0.74rem;color:var(--text-muted);">
        <strong>Provisional (*) Policy:</strong> If a beat writer or national insider breaks an injury/out/IR/elevation/waiver update before official 49ers.com &amp; NFL.com tables refresh, the player is immediately flagged with a dashed amber <strong>*</strong> provisional badge across the roster until official sources confirm it.
      </div>
    </div>

    <div class="news-stack">
      ${{filtered.map(it => {{
        const cardCls = it.triggers_provisional ? "prov-card" : (it.kind === "social" ? "social-card" : "beat-card");
        const catCls = it.kind === "social" ? "status-info" : (it.category === "Beat Article" ? "status-ok" : "status-warn");
        const showFullBody = it.kind === "social" || (it.summary && it.summary.toLowerCase() !== it.title.toLowerCase());
        const mentioned = findMentionedPlayers((it.title || "") + " " + (it.summary || ""));
        const mentionHtml = mentioned.length ? `
          <div style="display:flex;flex-wrap:wrap;gap:6px;margin-bottom:8px;">
            ${{mentioned.map(mp => `
              <button type="button" class="depth-chip" data-player-key="${{esc(mp.modalKey)}}">
                ${{mp.p.jersey ? `<span class="depth-num">#${{esc(mp.p.jersey)}}</span>` : ""}}
                <span>${{esc(mp.p.name)}}</span>
                <span class="unit-tag">${{esc(mp.p.pos)}}</span>
              </button>
            `).join("")}}
          </div>
        ` : "";
        return `
          <article class="news-card ${{cardCls}}">
            <div class="news-meta">
              <div style="display:flex;align-items:center;gap:7px;flex-wrap:wrap;">
                <span class="status-pill ${{catCls}}">${{esc(it.category)}}</span>
                <strong>${{esc(it.source)}}</strong>
                ${{it.handle ? `<span class="unit-tag">${{esc(it.handle)}}</span>` : ""}}
                ${{it.outlet && it.outlet !== it.source ? `<span>· ${{esc(it.outlet)}}</span>` : ""}}
                ${{it.triggers_provisional ? `<span class="status-pill status-prov">* Provisional Roster Signal</span>` : ""}}
              </div>
              <div class="num"><strong>${{esc(it.age)}}</strong> · ${{esc(it.published_pt)}}</div>
            </div>
            ${{it.kind === "article" ? `<h3 class="news-title">${{esc(it.title)}}</h3>` : ""}}
            ${{showFullBody ? `<div class="news-body">${{esc(it.summary || it.title)}}</div>` : ""}}
            ${{mentionHtml}}
            ${{it.url ? `<a class="news-link" href="${{esc(it.url)}}" target="_blank" rel="noopener noreferrer">${{it.kind === "social" ? "View Original Bluesky Post →" : "Read Full Report →"}}</a>` : ""}}
          </article>
        `;
      }}).join("") || `<div class="table-card"><div class="empty-state">No 49ers news items match this filter.</div></div>`}}
    </div>
  `;

  root.querySelectorAll("[data-nf]").forEach(btn => btn.addEventListener("click", () => {{
    STATE.newsFilter = btn.getAttribute("data-nf"); renderNewsPanel();
  }}));
  bindPlayerButtons(root);
  const inp = document.getElementById("news-search");
  if (inp) {{
    inp.addEventListener("input", () => {{
      const pos = inp.selectionStart; STATE.newsSearch = inp.value; renderNewsPanel();
      const inp2 = document.getElementById("news-search");
      if (inp2) {{ inp2.focus(); inp2.setSelectionRange(pos, pos); }}
    }});
  }}
}}

/* ===================== TAB: 49ERS #1 SEED SCENARIOS (WEEK BY WEEK) ===================== */
function renderScenariosPanel() {{
  const sc = PO.sf_scenarios;
  const root = document.getElementById("panel-root");
  if (!sc) {{
    root.innerHTML = `<div class="table-card"><div class="empty-state">Scenario data unavailable.</div></div>`;
    return;
  }}
  const challengers = sc.challengers || [];
  const elimNotes = sc.eliminated_notes || [];

  const topBanner = `
    <div class="sf-futures-bar">
      <div style="display:flex;align-items:center;gap:10px;">
        ${{teamLogo("SF", "tlogo-lg")}}
        <div>
          <div style="font-weight:800;font-size:1.05rem;">San Francisco 49ers — Week-by-Week Path to the NFC #1 Seed</div>
          <div style="font-size:0.78rem;color:var(--text-muted);">
            SF ${{esc(sc.sf_record)}} (${{esc(sc.sf_conf_record)}} NFC · SOV ${{sc.sf_sov.toFixed(3)}}) ·
            ${{challengers.length ? `${{challengers.length}} challenger(s) still mathematically alive` : "Clinched #1 Seed!"}}
          </div>
        </div>
      </div>
      <div class="sf-fut-metrics">
        <div class="sf-fut-item"><span class="sf-fut-k">NFC #1 Seed Prob</span><span class="sf-fut-v" style="color:var(--scarlet);">${{sc.sf_seed1_prob}}%</span></div>
        <div class="sf-fut-item"><span class="sf-fut-k">Clinch by End of Wk 17</span><span class="sf-fut-v" style="color:var(--ok-fg);">${{sc.clinch_by_w17_prob}}%</span></div>
        <div class="sf-fut-item"><span class="sf-fut-k">Outright Magic #</span><span class="sf-fut-v">${{sc.magic_number}}</span></div>
        <button type="button" class="pill active" id="jump-chal-btn">Watch Challenger Games →</button>
      </div>
    </div>
  `;

  const weeklyHtml = (sc.weekly || []).map(w => {{
    const statusCls = w.status.includes("CANNOT") ? "status-warn" : (w.status.includes("PRIMARY") || w.status.includes("CLINCHED") ? "status-ok" : "status-info");
    return `
      <div class="scen-week-card ${{w.week === 17 && w.can_clinch ? "clinch-week" : ""}}">
        <div class="scen-week-head">
          <div style="display:flex;align-items:center;gap:10px;flex-wrap:wrap;">
            <strong style="font-size:1.02rem;">${{esc(w.label)}}</strong>
            <span class="status-pill ${{statusCls}}">${{esc(w.status)}}</span>
          </div>
          <span style="font-size:0.76rem;color:var(--text-muted);font-weight:700;">${{(w.paths || []).length}} scenario(s)</span>
        </div>
        <div class="scen-week-body">
          <div style="font-size:0.86rem;color:var(--text);font-weight:600;">${{esc(w.headline)}}</div>
          ${{(w.paths || []).map(p => {{
            const is100 = p.sf_seed1_after === 100 || p.sf_seed1_after === 100.0;
            const probBadge = is100
              ? `<span class="status-pill status-ok">✓ 100% CLINCHED</span>`
              : (p.sf_seed1_after != null ? `<span class="status-pill status-info">SF #1 Seed → ${{p.sf_seed1_after}}%</span>` : `<span class="status-pill status-warn">Tiebreaker Dependent</span>`);
            return `
              <div class="scen-path ${{is100 ? "clinch-100" : ""}}">
                <div class="scen-path-top">
                  <div>
                    <span class="status-pill ${{is100 ? "status-ok" : "status-warn"}}" style="margin-right:6px;">${{esc(p.tag)}}</span>
                    <strong>${{esc(p.title)}}</strong>
                  </div>
                  <div>${{probBadge}}</div>
                </div>
                <div style="font-size:0.82rem;color:var(--text-muted);">${{esc(p.detail)}}</div>
              </div>
            `;
          }}).join("")}}
        </div>
      </div>
    `;
  }}).join("");

  const tbHtml = `
    <div class="table-card" style="margin-top:16px;">
      <div class="group-head">
        <span>NFC #1 Seed Tiebreaker Breakdown (49ers vs. Remaining Challengers)</span>
        <span class="g-cnt">NFL Rules: H2H → Conf → Common (4+) → SOV</span>
      </div>
      <div class="table-scroll">
        <table>
          <thead><tr>
            <th>Challenger</th><th>Record (Max W)</th><th>#1 Seed %</th><th>H2H vs SF</th><th>Conf Record</th><th>Common Games (5 Opps)</th><th>SOV</th><th>Tiebreaker Verdict</th>
          </tr></thead>
          <tbody>
            <tr class="sf-highlight">
              <td><div class="team-cell">${{teamLogo("SF", "tlogo")}}<strong>San Francisco 49ers</strong></div></td>
              <td class="num"><strong>${{esc(sc.sf_record)}}</strong> (Max 16)</td>
              <td class="num"><strong>${{sc.sf_seed1_prob}}%</strong></td>
              <td>—</td>
              <td class="num"><strong>${{esc(sc.sf_conf_record)}}</strong></td>
              <td>2 NFC games left (PHI, ARI)</td>
              <td class="num"><strong>${{sc.sf_sov.toFixed(3)}}</strong></td>
              <td><strong>Controls own destiny</strong> — any 2 wins lock #1 outright</td>
            </tr>
            ${{challengers.map(c => `
              <tr>
                <td><div class="team-cell">${{teamLogo(c.abbr, "tlogo")}}<div><strong>#${{c.current_seed}} ${{esc(c.name)}}</strong><div class="unit-tag">${{esc(c.division)}}</div></div></div></td>
                <td class="num"><strong>${{esc(c.record)}}</strong> (Max ${{c.max_wins}})</td>
                <td class="num"><strong>${{c.seed1_prob}}%</strong></td>
                <td>${{esc(c.h2h_vs_sf)}}</td>
                <td class="num">${{esc(c.conf_record)}}</td>
                <td style="font-size:0.78rem;">
                  <strong>SF ${{esc(c.common.sf_rec)}}</strong> vs <strong>${{esc(c.abbr)}} ${{esc(c.common.opp_rec)}}</strong>
                  <div class="unit-tag">${{esc((c.common.opponents || []).join(", "))}}</div>
                </td>
                <td class="num">${{c.sov.toFixed(3)}}</td>
                <td style="font-size:0.78rem;max-width:310px;">${{esc(c.verdict)}}</td>
              </tr>
            `).join("")}}
          </tbody>
        </table>
      </div>
      ${{elimNotes.length ? `
        <div style="padding:10px 14px;background:var(--surface-2);border-top:1px solid var(--border);font-size:0.78rem;color:var(--text-muted);">
          <strong>Mathematically Eliminated from #1 Seed on Tiebreaker:</strong>
          ${{elimNotes.map(e => `${{esc(e.name)}} (${{esc(e.record)}}) — ${{esc(e.reason)}}`).join(" · ")}}
        </div>
      ` : ""}}
    </div>
  `;

  root.innerHTML = topBanner + `<div class="scen-stack">${{weeklyHtml}}</div>` + tbHtml;
  const jb = document.getElementById("jump-chal-btn");
  if (jb) jb.addEventListener("click", () => {{ STATE.tab = "challengers"; renderAll(); }});
}}

/* ===================== TAB: CHALLENGER GAMES FOR THE 49ERS #1 SEED ===================== */
function renderChallengersPanel() {{
  const allGames = (PO.challenger_games || []).filter(g => !g.completed && g.state !== "post");
  const sc = PO.sf_scenarios || {{}};
  const challengers = sc.challengers || [];
  const root = document.getElementById("panel-root");

  if (STATE.chalFilter === "upcoming") STATE.chalFilter = "all";
  let filtered = allGames;
  if (STATE.chalFilter !== "all") filtered = allGames.filter(g => g.away === STATE.chalFilter || g.home === STATE.chalFilter);

  // Group by week
  const byWeek = [];
  const seenW = new Map();
  filtered.forEach(g => {{
    if (!seenW.has(g.week)) {{
      const obj = {{ week: g.week, games: [] }};
      seenW.set(g.week, obj);
      byWeek.push(obj);
    }}
    seenW.get(g.week).games.push(g);
  }});

  const controlsHtml = `
    <div class="sf-futures-bar">
      <div style="display:flex;align-items:center;gap:10px;flex-wrap:wrap;">
        <div>
          <div style="font-weight:800;font-size:1rem;">NFC #1 Seed Challenger Games — Remaining Schedule &amp; Live Impact</div>
          <div style="font-size:0.77rem;color:var(--text-muted);">Only remaining unplayed games for teams still chasing San Francisco (${{esc(sc.sf_record || "13-1")}} · ${{sc.sf_seed1_prob ?? "—"}}% #1 Seed); completed games are already reflected in standings &amp; odds.</div>
        </div>
      </div>
      <div class="seed1-chips">
        <span style="font-size:0.74rem;color:var(--text-muted);font-weight:700;">Active Challengers:</span>
        ${{challengers.map(c => `
          <span class="seed1-chip lead">
            ${{teamLogo(c.abbr, "tlogo-sm")}}
            #${{c.current_seed}} ${{esc(c.abbr)}} (${{esc(c.record)}}) · <strong>${{c.seed1_prob}}%</strong>
          </span>
        `).join("") || `<span class="status-pill status-ok">None — SF Clinched #1!</span>`}}
      </div>
    </div>
    <div class="controls-bar">
      <div class="controls-row">
        <div class="pill-group">
          <button type="button" class="pill ${{STATE.chalFilter === "all" ? "active" : ""}}" data-cf="all">All Remaining (${{allGames.length}})</button>
          ${{challengers.map(c => {{
            const cnt = allGames.filter(g => g.away === c.abbr || g.home === c.abbr).length;
            return `<button type="button" class="pill pos-pill ${{STATE.chalFilter === c.abbr ? "active" : ""}}" data-cf="${{c.abbr}}">${{esc(c.name)}} (${{cnt}})</button>`;
          }}).join("")}}
        </div>
        <button type="button" class="pill" id="jump-scen-btn">← Back to #1 Seed Scenarios</button>
      </div>
    </div>
  `;

  const bodyHtml = byWeek.map(wk => `
    <div class="tx-month">
      <h3>Week ${{wk.week}} Remaining Challenger Games (${{wk.games.length}})</h3>
      <div class="sf-games-stack">
        ${{wk.games.map(g => {{
          const isLive = g.state === "in";
          const v = g.venue || {{}};
          const ch = g.channels || {{ tv: [], streaming: [], display: g.broadcast || "TBD" }};
          const wx = g.weather;
          const rootCls = g.both_challengers ? "h2h" : "";
          const awayP = g.market_away_prob ?? g.model_away_prob;
          const homeP = g.market_home_prob ?? g.model_home_prob;

          return `
            <article class="chal-card ${{g.both_challengers ? "h2h-clash" : ""}}">
              <div class="sfg-head" style="${{g.both_challengers ? "background:linear-gradient(90deg,var(--scarlet-soft),var(--gold-soft));border-bottom:2px solid var(--gold);" : ""}}">
                <div class="sfg-matchup">
                  <span class="status-pill ${{g.both_challengers ? "status-out" : "status-warn"}}">
                    ${{g.both_challengers ? "HEAD-TO-HEAD CHALLENGER CLASH" : "WEEK " + g.week + " CHALLENGER"}}
                  </span>
                  <div class="team-cell">
                    ${{teamLogo(g.away, "tlogo")}}
                    <strong>${{g.away_seed ? "#" + g.away_seed + " " : ""}}${{esc(g.away_name || g.away)}}</strong>
                    <span class="unit-tag">(${{esc(g.away_record)}})</span>
                    ${{g.away_is_challenger ? `<span class="clinch-tag elim">Challenger</span>` : ""}}
                    ${{isLive ? `<strong style="font-size:1.05rem;margin-left:4px;">${{g.away_score}}</strong>` : ""}}
                  </div>
                  <span style="font-weight:800;color:var(--text-muted);">@</span>
                  <div class="team-cell">
                    ${{teamLogo(g.home, "tlogo")}}
                    <strong>${{g.home_seed ? "#" + g.home_seed + " " : ""}}${{esc(g.home_name || g.home)}}</strong>
                    <span class="unit-tag">(${{esc(g.home_record)}})</span>
                    ${{g.home_is_challenger ? `<span class="clinch-tag elim">Challenger</span>` : ""}}
                    ${{isLive ? `<strong style="font-size:1.05rem;margin-left:4px;">${{g.home_score}}</strong>` : ""}}
                  </div>
                </div>
                <div style="display:flex;align-items:center;gap:8px;flex-wrap:wrap;">
                  <span class="root-badge ${{rootCls}}">
                    ${{g.root_for_abbr ? teamLogo(g.root_for_abbr, "tlogo-sm") : ""}}
                    ${{esc(g.root_for_label)}}
                  </span>
                  <span style="font-size:0.8rem;font-weight:700;color:var(--text-muted);">${{isLive ? "LIVE · " + esc(g.status_detail) : esc(g.kickoff_pt)}}</span>
                </div>
              </div>

              <div class="sfg-body">
                <div class="impact-banner">
                  <strong>49ers #1 Seed Impact:</strong> ${{esc(g.impact_note)}}
                </div>
                <div class="sfg-info-grid">
                  <div class="sfg-info-box">
                    <div>
                      <div class="spot-box-label">Where &amp; Watch</div>
                      <div style="font-weight:800;font-size:0.86rem;margin-top:2px;">${{esc(v.name || "TBD")}} · ${{esc(v.location || "")}}</div>
                      <div class="spot-box-sub">${{esc(ch.display)}}</div>
                    </div>
                  </div>
                  <div class="sfg-info-box">
                    <div>
                      <div class="spot-box-label">Weather Forecast</div>
                      <div style="font-weight:800;font-size:0.86rem;margin-top:2px;">${{wx ? esc(wx.summary) : esc(v.roof || "Outdoor")}}</div>
                    </div>
                  </div>
                  <div class="sfg-info-box">
                    <div>
                      <div class="spot-box-label">Odds &amp; Win Probability</div>
                      <div style="font-weight:800;font-size:0.86rem;margin-top:2px;">
                        ${{esc(g.spread_details || g.fpi_spread_str + "*")}} · O/U ${{g.over_under ?? "TBD"}}
                        ${{g.away_ml || g.home_ml ? ` · ML ${{esc(g.away_ml)}}/${{esc(g.home_ml)}}` : ""}}
                      </div>
                      <div class="spot-box-sub">${{esc(g.away)}} ${{awayP}}% vs ${{esc(g.home)}} ${{homeP}}% · Proj ${{g.proj_away_pts ?? "—"}}–${{g.proj_home_pts ?? "—"}}</div>
                    </div>
                  </div>
                </div>
              </div>
            </article>
          `;
        }}).join("")}}
      </div>
    </div>
  `).join("") || `<div class="table-card"><div class="empty-state">No remaining challenger games — all regular-season challenger games are finished.</div></div>`;

  root.innerHTML = controlsHtml + bodyHtml;
  root.querySelectorAll("[data-cf]").forEach(btn => btn.addEventListener("click", () => {{
    STATE.chalFilter = btn.getAttribute("data-cf"); renderChallengersPanel();
  }}));
  const sb = document.getElementById("jump-scen-btn");
  if (sb) sb.addEventListener("click", () => {{ STATE.tab = "scenarios"; renderAll(); }});
}}

/* ===================== TAB 4: INTERACTIVE PLAYOFF BRACKET -> SUPER BOWL LXI ===================== */
function jsRoundHalf(v) {{ return Math.round(v * 2) / 2; }}
function jsProbToAmerican(p) {{
  p = Math.max(0.01, Math.min(0.99, p));
  if (p >= 0.5) return String(-Math.round((p / (1 - p)) * 100 / 5) * 5);
  return "+" + String(Math.round(((1 - p) / p) * 100 / 5) * 5);
}}
function jsPredictMatch(hiAbbr, loAbbr, hiSeed, loSeed, neutral, pickKey) {{
  const th = TEAM_RATINGS[hiAbbr] || {{ fpi: 0, ppg: 22, papg: 22 }};
  const tl = TEAM_RATINGS[loAbbr] || {{ fpi: 0, ppg: 22, papg: 22 }};
  const marginH = (th.fpi - tl.fpi) + (neutral ? 0 : 2.2);
  const pH = 1 / (1 + Math.exp(-Math.max(-35, Math.min(35, marginH * 0.146))));
  const pL = 1 - pH;
  const rawOu = ((th.ppg + tl.papg) + (tl.ppg + th.papg)) / 2 - 0.8;
  const ou = jsRoundHalf(Math.max(38.5, Math.min(55.5, rawOu)));
  let projH = Math.max(10, Math.round((ou + marginH) / 2));
  let projL = Math.max(10, Math.round((ou - marginH) / 2));
  if (projH === projL) {{
    const bump = Math.abs(marginH) < 1.5 ? 1 : 3;
    if (marginH >= 0) projH += bump; else projL += bump;
  }}
  const fav = marginH >= 0 ? hiAbbr : loAbbr;
  const sp = jsRoundHalf(Math.abs(marginH));
  const spread = sp < 0.5 ? "PK" : `${{fav}} -${{sp % 1 ? sp.toFixed(1) : sp}}`;

  const modelWinner = pH >= 0.5 ? hiAbbr : loAbbr;
  const override = STATE.bracketPicks[pickKey];
  const winner = (override === hiAbbr || override === loAbbr) ? override : modelWinner;
  const winnerSeed = winner === hiAbbr ? hiSeed : loSeed;
  const isCustom = winner !== modelWinner;

  return {{
    key: pickKey, home: hiAbbr, home_seed: hiSeed, away: loAbbr, away_seed: loSeed,
    neutral, home_win_prob: Math.round(pH * 1000) / 10, away_win_prob: Math.round(pL * 1000) / 10,
    spread, over_under: ou, home_ml: jsProbToAmerican(pH), away_ml: jsProbToAmerican(pL),
    proj_home_score: projH, proj_away_score: projL, winner, winner_seed: winnerSeed, isCustom
  }};
}}

function computeDynamicBracket() {{
  const base = (PO.brackets && PO.brackets[STATE.bracketMode]) || (PO.brackets && PO.brackets.projected);
  if (!base) return null;

  function buildConf(confKey) {{
    const seedsArr = base[confKey].seeds;
    const s = {{}};
    seedsArr.forEach(x => {{ s[x.seed] = x.abbr; }});
    const wc = [
      jsPredictMatch(s[2], s[7], 2, 7, false, `${{confKey}}_wc_0`),
      jsPredictMatch(s[3], s[6], 3, 6, false, `${{confKey}}_wc_1`),
      jsPredictMatch(s[4], s[5], 4, 5, false, `${{confKey}}_wc_2`)
    ];
    const wcWin = wc.map(g => ({{ seed: g.winner_seed, abbr: g.winner }})).sort((a, b) => a.seed - b.seed);
    const lowest = wcWin[wcWin.length - 1];
    const div = [
      jsPredictMatch(s[1], lowest.abbr, 1, lowest.seed, false, `${{confKey}}_div_0`),
      jsPredictMatch(wcWin[0].abbr, wcWin[1].abbr, wcWin[0].seed, wcWin[1].seed, false, `${{confKey}}_div_1`)
    ];
    const divWin = div.map(g => ({{ seed: g.winner_seed, abbr: g.winner }})).sort((a, b) => a.seed - b.seed);
    const cc = jsPredictMatch(divWin[0].abbr, divWin[1].abbr, divWin[0].seed, divWin[1].seed, false, `${{confKey}}_cc`);
    return {{ bye: {{ seed: 1, abbr: s[1] }}, wc, div, cc, champion: cc.winner, champion_seed: cc.winner_seed }};
  }}

  const afc = buildConf("afc");
  const nfc = buildConf("nfc");
  const sb = jsPredictMatch(nfc.champion, afc.champion, nfc.champion_seed, afc.champion_seed, true, "sb_lxi");
  return {{ afc, nfc, sb }};
}}

function matchCardHtml(g, label) {{
  const awayWin = g.winner === g.away;
  const homeWin = g.winner === g.home;
  return `
    <div class="bk-match">
      <div class="bk-match-head">
        <span>${{esc(label)}}</span>
        <span>${{g.isCustom ? "Custom Pick" : (g.neutral ? "Neutral" : "@" + esc(g.home))}}</span>
      </div>
      <button type="button" class="bk-team-btn ${{awayWin ? "winner" : ""}}" data-pick-key="${{g.key}}" data-pick-team="${{g.away}}">
        <span class="bk-team-left">
          <span class="bk-seed">#${{g.away_seed}}</span>
          ${{teamLogo(g.away, "tlogo-sm")}}
          <span>${{esc(g.away)}}</span>
        </span>
        <span style="display:flex;align-items:center;gap:5px;">
          <span class="bk-prob">${{g.away_win_prob}}%</span>
          <span class="bk-score">${{g.proj_away_score}}</span>
        </span>
      </button>
      <button type="button" class="bk-team-btn ${{homeWin ? "winner" : ""}}" data-pick-key="${{g.key}}" data-pick-team="${{g.home}}">
        <span class="bk-team-left">
          <span class="bk-seed">#${{g.home_seed}}</span>
          ${{teamLogo(g.home, "tlogo-sm")}}
          <span>${{esc(g.home)}}</span>
        </span>
        <span style="display:flex;align-items:center;gap:5px;">
          <span class="bk-prob">${{g.home_win_prob}}%</span>
          <span class="bk-score">${{g.proj_home_score}}</span>
        </span>
      </button>
      <div class="bk-odds">
        <span>${{esc(g.spread)}}</span>
        <span>O/U ${{g.over_under}}</span>
      </div>
    </div>
  `;
}}

function renderBracketPanel() {{
  const bk = computeDynamicBracket();
  const root = document.getElementById("panel-root");
  if (!bk) {{
    root.innerHTML = `<div class="table-card"><div class="empty-state">Bracket data unavailable.</div></div>`;
    return;
  }}
  const customCount = Object.keys(STATE.bracketPicks).length;
  const sb = bk.sb;
  const champInfo = TEAM_RATINGS[sb.winner] || {{ name: sb.winner }};

  const allGamesTable = [
    ...bk.afc.wc.map(g => ({{ round: "AFC Wild Card", g }})),
    ...bk.nfc.wc.map(g => ({{ round: "NFC Wild Card", g }})),
    ...bk.afc.div.map(g => ({{ round: "AFC Divisional", g }})),
    ...bk.nfc.div.map(g => ({{ round: "NFC Divisional", g }})),
    {{ round: "AFC Championship", g: bk.afc.cc }},
    {{ round: "NFC Championship", g: bk.nfc.cc }},
    {{ round: "Super Bowl LXI", g: sb }}
  ];

  const sbCardHtml = `
    <div class="bk-match sb-card">
      <div class="bk-match-head" style="background:var(--gold-soft);color:var(--text);">
        <span>Feb 14, 2027</span>
        <span>SoFi Stadium, Inglewood (LA)</span>
      </div>
      <button type="button" class="bk-team-btn ${{sb.winner === sb.away ? "winner" : ""}}" data-pick-key="${{sb.key}}" data-pick-team="${{sb.away}}">
        <span class="bk-team-left">
          <span class="bk-seed">AFC #${{sb.away_seed}}</span>
          ${{teamLogo(sb.away, "tlogo")}}
          <span>${{esc(sb.away)}}</span>
        </span>
        <span style="display:flex;align-items:center;gap:6px;">
          <span class="bk-prob">${{sb.away_win_prob}}%</span>
          <span class="bk-score">${{sb.proj_away_score}}</span>
        </span>
      </button>
      <button type="button" class="bk-team-btn ${{sb.winner === sb.home ? "winner" : ""}}" data-pick-key="${{sb.key}}" data-pick-team="${{sb.home}}">
        <span class="bk-team-left">
          <span class="bk-seed">NFC #${{sb.home_seed}}</span>
          ${{teamLogo(sb.home, "tlogo")}}
          <span>${{esc(sb.home)}}</span>
        </span>
        <span style="display:flex;align-items:center;gap:6px;">
          <span class="bk-prob">${{sb.home_win_prob}}%</span>
          <span class="bk-score">${{sb.proj_home_score}}</span>
        </span>
      </button>
      <div class="bk-odds">
        <span>Line: ${{esc(sb.spread)}}</span>
        <span>O/U ${{sb.over_under}}</span>
      </div>
      <div class="bk-odds" style="border-top:none;padding-top:0;">
        <span>ML: ${{esc(sb.away)}} ${{esc(sb.away_ml)}}</span>
        <span>${{esc(sb.home)}} ${{esc(sb.home_ml)}}</span>
      </div>
      <div class="sb-champ-banner">
        <div class="sb-champ-label">${{sb.isCustom ? "Your Custom Super Bowl LXI Pick" : "Projected Super Bowl LXI Champion"}}</div>
        <div class="sb-champ-team">
          ${{teamLogo(sb.winner, "tlogo-lg")}}
          <span>${{esc(champInfo.name || sb.winner)}}</span>
        </div>
        <div style="font-size:0.74rem;opacity:0.9;margin-top:4px;">
          ${{sb.isCustom
            ? `Model Proj: ${{esc(sb.home)}} ${{sb.proj_home_score}} – ${{esc(sb.away)}} ${{sb.proj_away_score}} (FPI fav: ${{esc(sb.home_win_prob >= 50 ? sb.home : sb.away)}})`
            : `Proj Final: ${{esc(sb.home)}} ${{sb.proj_home_score}} – ${{esc(sb.away)}} ${{sb.proj_away_score}}`}}
        </div>
      </div>
    </div>
  `;

  if (isMobileLayout()) {{
    const mr = STATE.mobileBracketRound || "wc";
    let roundHtml = "";
    if (mr === "wc") {{
      roundHtml = `
        <div class="bk-col-head nfc" style="margin-bottom:8px;">NFC Wild Card</div>
        <div class="m-card-list" style="margin-bottom:14px;">
          <div class="bk-bye" style="border-color:var(--scarlet);">
            <div style="font-size:0.68rem;text-transform:uppercase;font-weight:800;color:var(--scarlet);">#1 Seed · First-Round Bye</div>
            <div style="display:flex;align-items:center;gap:6px;margin-top:4px;font-weight:800;">
              ${{teamLogo(bk.nfc.bye.abbr, "tlogo")}} #1 ${{esc(bk.nfc.bye.abbr)}} (${{esc((TEAM_RATINGS[bk.nfc.bye.abbr] || {{}}).record || "")}})
            </div>
          </div>
          ${{matchCardHtml(bk.nfc.wc[0], "NFC WC · #7 @ #2")}}
          ${{matchCardHtml(bk.nfc.wc[1], "NFC WC · #6 @ #3")}}
          ${{matchCardHtml(bk.nfc.wc[2], "NFC WC · #5 @ #4")}}
        </div>
        <div class="bk-col-head afc" style="margin-bottom:8px;">AFC Wild Card</div>
        <div class="m-card-list">
          <div class="bk-bye">
            <div style="font-size:0.68rem;text-transform:uppercase;font-weight:800;color:var(--gold);">#1 Seed · First-Round Bye</div>
            <div style="display:flex;align-items:center;gap:6px;margin-top:4px;font-weight:800;">
              ${{teamLogo(bk.afc.bye.abbr, "tlogo")}} #1 ${{esc(bk.afc.bye.abbr)}} (${{esc((TEAM_RATINGS[bk.afc.bye.abbr] || {{}}).record || "")}})
            </div>
          </div>
          ${{matchCardHtml(bk.afc.wc[0], "AFC WC · #7 @ #2")}}
          ${{matchCardHtml(bk.afc.wc[1], "AFC WC · #6 @ #3")}}
          ${{matchCardHtml(bk.afc.wc[2], "AFC WC · #5 @ #4")}}
        </div>
      `;
    }} else if (mr === "div") {{
      roundHtml = `
        <div class="bk-col-head nfc" style="margin-bottom:8px;">NFC Divisional Round</div>
        <div class="m-card-list" style="margin-bottom:14px;">
          ${{matchCardHtml(bk.nfc.div[0], "NFC Div · Lowest @ #1")}}
          ${{matchCardHtml(bk.nfc.div[1], "NFC Div · Remaining")}}
        </div>
        <div class="bk-col-head afc" style="margin-bottom:8px;">AFC Divisional Round</div>
        <div class="m-card-list">
          ${{matchCardHtml(bk.afc.div[0], "AFC Div · Lowest @ #1")}}
          ${{matchCardHtml(bk.afc.div[1], "AFC Div · Remaining")}}
        </div>
      `;
    }} else if (mr === "cc") {{
      roundHtml = `
        <div class="bk-col-head nfc" style="margin-bottom:8px;">NFC Championship</div>
        <div class="m-card-list" style="margin-bottom:14px;">
          ${{matchCardHtml(bk.nfc.cc, "NFC Title Game")}}
        </div>
        <div class="bk-col-head afc" style="margin-bottom:8px;">AFC Championship</div>
        <div class="m-card-list">
          ${{matchCardHtml(bk.afc.cc, "AFC Title Game")}}
        </div>
      `;
    }} else {{
      roundHtml = `
        <div class="bk-col-head sb" style="margin-bottom:8px;">Super Bowl LXI</div>
        ${{sbCardHtml}}
      `;
    }}

    root.innerHTML = `
      <div class="controls-bar">
        <div class="pill-group">
          <button type="button" class="pill ${{STATE.bracketMode === "projected" ? "active" : ""}}" data-bmode="projected">Projected Seeds</button>
          <button type="button" class="pill ${{STATE.bracketMode === "current" ? "active" : ""}}" data-bmode="current">Live Seeds</button>
          ${{customCount ? `<button type="button" class="pill pos-pill active" id="reset-picks">Reset ${{customCount}}</button>` : ""}}
        </div>
        <div style="font-size:0.73rem;color:var(--text-muted);">Tap any team to pick an upset — bracket auto re-seeds!</div>
      </div>
      <div class="m-bk-tabs" role="tablist">
        <button type="button" class="m-bk-tab ${{mr === "wc" ? "active" : ""}}" data-mbk="wc">Wild Card</button>
        <button type="button" class="m-bk-tab ${{mr === "div" ? "active" : ""}}" data-mbk="div">Divisional</button>
        <button type="button" class="m-bk-tab ${{mr === "cc" ? "active" : ""}}" data-mbk="cc">Conf. Titles</button>
        <button type="button" class="m-bk-tab ${{mr === "sb" ? "active" : ""}}" data-mbk="sb">Super Bowl</button>
      </div>
      ${{roundHtml}}
    `;
    root.querySelectorAll("[data-mbk]").forEach(btn => btn.addEventListener("click", () => {{
      STATE.mobileBracketRound = btn.getAttribute("data-mbk");
      renderBracketPanel();
    }}));
    root.querySelectorAll("[data-bmode]").forEach(btn => btn.addEventListener("click", () => {{
      STATE.bracketMode = btn.getAttribute("data-bmode");
      STATE.bracketPicks = {{}};
      renderBracketPanel();
    }}));
    const resetBtnM = document.getElementById("reset-picks");
    if (resetBtnM) resetBtnM.addEventListener("click", () => {{
      STATE.bracketPicks = {{}};
      renderBracketPanel();
    }});
    root.querySelectorAll("[data-pick-key]").forEach(btn => btn.addEventListener("click", () => {{
      const k = btn.getAttribute("data-pick-key");
      const tm = btn.getAttribute("data-pick-team");
      STATE.bracketPicks[k] = tm;
      renderBracketPanel();
    }}));
    return;
  }}

  root.innerHTML = `
    <div class="controls-bar">
      <div class="controls-row">
        <div class="pill-group">
          <button type="button" class="pill ${{STATE.bracketMode === "projected" ? "active" : ""}}" data-bmode="projected">Projected Final Seeds (Monte Carlo)</button>
          <button type="button" class="pill ${{STATE.bracketMode === "current" ? "active" : ""}}" data-bmode="current">If Playoffs Started Today (Live Seeds)</button>
        </div>
        <div class="pill-group">
          ${{customCount ? `<button type="button" class="pill pos-pill active" id="reset-picks">Reset ${{customCount}} Custom Pick(s)</button>` : `<span style="font-size:0.78rem;color:var(--text-muted);font-weight:600;">Tip: Click any team to simulate an upset (auto NFL re-seeding!)</span>`}}
        </div>
      </div>
    </div>

    <div class="bracket-scroll">
      <div class="bracket-board">
        <!-- AFC WILD CARD -->
        <div class="bk-col">
          <div class="bk-col-head afc">AFC Wild Card</div>
          <div class="bk-cards">
            <div class="bk-bye">
              <div style="font-size:0.68rem;text-transform:uppercase;font-weight:800;color:var(--gold);">#1 Seed · First-Round Bye</div>
              <div style="display:flex;align-items:center;gap:6px;margin-top:4px;font-weight:800;">
                ${{teamLogo(bk.afc.bye.abbr, "tlogo")}} #1 ${{esc(bk.afc.bye.abbr)}} (${{esc((TEAM_RATINGS[bk.afc.bye.abbr] || {{}}).record || "")}})
              </div>
            </div>
            ${{matchCardHtml(bk.afc.wc[0], "AFC WC · #7 @ #2")}}
            ${{matchCardHtml(bk.afc.wc[1], "AFC WC · #6 @ #3")}}
            ${{matchCardHtml(bk.afc.wc[2], "AFC WC · #5 @ #4")}}
          </div>
        </div>

        <!-- AFC DIVISIONAL -->
        <div class="bk-col">
          <div class="bk-col-head afc">AFC Divisional</div>
          <div class="bk-cards">
            ${{matchCardHtml(bk.afc.div[0], "AFC Div · Lowest @ #1")}}
            ${{matchCardHtml(bk.afc.div[1], "AFC Div · Remaining")}}
          </div>
        </div>

        <!-- AFC CHAMPIONSHIP -->
        <div class="bk-col">
          <div class="bk-col-head afc">AFC Championship</div>
          <div class="bk-cards">
            ${{matchCardHtml(bk.afc.cc, "AFC Title Game")}}
          </div>
        </div>

        <!-- SUPER BOWL LXI CENTER -->
        <div class="bk-col">
          <div class="bk-col-head sb">Super Bowl LXI</div>
          <div class="bk-cards">
            ${{sbCardHtml}}
          </div>
        </div>

        <!-- NFC CHAMPIONSHIP -->
        <div class="bk-col">
          <div class="bk-col-head nfc">NFC Championship</div>
          <div class="bk-cards">
            ${{matchCardHtml(bk.nfc.cc, "NFC Title Game")}}
          </div>
        </div>

        <!-- NFC DIVISIONAL -->
        <div class="bk-col">
          <div class="bk-col-head nfc">NFC Divisional</div>
          <div class="bk-cards">
            ${{matchCardHtml(bk.nfc.div[0], "NFC Div · Lowest @ #1")}}
            ${{matchCardHtml(bk.nfc.div[1], "NFC Div · Remaining")}}
          </div>
        </div>

        <!-- NFC WILD CARD -->
        <div class="bk-col">
          <div class="bk-col-head nfc">NFC Wild Card</div>
          <div class="bk-cards">
            <div class="bk-bye" style="border-color:var(--scarlet);">
              <div style="font-size:0.68rem;text-transform:uppercase;font-weight:800;color:var(--scarlet);">#1 Seed · First-Round Bye</div>
              <div style="display:flex;align-items:center;gap:6px;margin-top:4px;font-weight:800;">
                ${{teamLogo(bk.nfc.bye.abbr, "tlogo")}} #1 ${{esc(bk.nfc.bye.abbr)}} (${{esc((TEAM_RATINGS[bk.nfc.bye.abbr] || {{}}).record || "")}})
              </div>
            </div>
            ${{matchCardHtml(bk.nfc.wc[0], "NFC WC · #7 @ #2")}}
            ${{matchCardHtml(bk.nfc.wc[1], "NFC WC · #6 @ #3")}}
            ${{matchCardHtml(bk.nfc.wc[2], "NFC WC · #5 @ #4")}}
          </div>
        </div>
      </div>
    </div>

    <div class="table-card" style="margin-top:16px;">
      <div class="group-head"><span>All Projected Playoff Games — Spreads, Over/Under &amp; Win Probabilities</span><span class="g-cnt">13 Games</span></div>
      <div class="table-scroll">
        <table>
          <thead><tr>
            <th>Round</th><th>Matchup</th><th>Selected Winner</th><th>Win %</th><th>Model Spread</th><th>Model O/U</th><th>Model Moneyline</th><th>Model Proj Score</th>
          </tr></thead>
          <tbody>
            ${{allGamesTable.map(({{ round, g }}) => {{
              const wProb = g.winner === g.home ? g.home_win_prob : g.away_win_prob;
              const isSb = round === "Super Bowl LXI";
              return `
                <tr class="${{isSb || g.home === "SF" || g.away === "SF" ? "sf-highlight" : ""}}">
                  <td><strong>${{esc(round)}}</strong></td>
                  <td>
                    <div class="team-cell">
                      ${{teamLogo(g.away, "tlogo-sm")}} #${{g.away_seed}} ${{esc(g.away)}}
                      <span class="unit-tag">${{g.neutral ? "vs" : "@"}}</span>
                      ${{teamLogo(g.home, "tlogo-sm")}} #${{g.home_seed}} ${{esc(g.home)}}
                    </div>
                  </td>
                  <td><div class="team-cell">${{teamLogo(g.winner, "tlogo-sm")}}<strong>${{esc(g.winner)}}</strong>${{g.isCustom ? ` <span class="status-pill status-warn">Pick</span>` : ""}}</div></td>
                  <td class="num"><strong>${{wProb}}%</strong></td>
                  <td class="num"><strong>${{esc(g.spread)}}</strong></td>
                  <td class="num">${{g.over_under}}</td>
                  <td class="num">${{esc(g.away)}} ${{esc(g.away_ml)}} / ${{esc(g.home)}} ${{esc(g.home_ml)}}</td>
                  <td class="num"><strong>${{esc(g.away)}} ${{g.proj_away_score}} – ${{esc(g.home)}} ${{g.proj_home_score}}</strong></td>
                </tr>
              `;
            }}).join("")}}
          </tbody>
        </table>
      </div>
    </div>
  `;

  root.querySelectorAll("[data-bmode]").forEach(btn => btn.addEventListener("click", () => {{
    STATE.bracketMode = btn.getAttribute("data-bmode");
    STATE.bracketPicks = {{}};
    renderBracketPanel();
  }}));
  const resetBtn = document.getElementById("reset-picks");
  if (resetBtn) resetBtn.addEventListener("click", () => {{
    STATE.bracketPicks = {{}};
    renderBracketPanel();
  }});
  root.querySelectorAll("[data-pick-key]").forEach(btn => btn.addEventListener("click", () => {{
    const k = btn.getAttribute("data-pick-key");
    const tm = btn.getAttribute("data-pick-team");
    STATE.bracketPicks[k] = tm;
    renderBracketPanel();
  }}));
}}

/* ===================== EXISTING TABS: RESERVE, PS, DEPTH, INJURIES, TRANSACTIONS ===================== */
function renderReserveOrPsPanel(mode) {{
  const isReserve = mode === "reserve";
  const combined = isReserve
    ? [...ROSTER_DATA.injured_reserve, ...ROSTER_DATA.reserve_other]
    : [...ROSTER_DATA.practice_squad];
  const badgeCls = isReserve ? "reserve" : "ps";
  const q = STATE.search.trim().toLowerCase();
  const list = combined.filter(p => {{
    if (isReserve && STATE.reserveFilter !== "All" && p.roster_list !== STATE.reserveFilter) return false;
    if (!q) return true;
    return p.name.toLowerCase().includes(q) || p.pos.toLowerCase().includes(q) || p.college.toLowerCase().includes(q) || String(p.jersey).includes(q);
  }});
  const reserveLists = ["All", ...Array.from(new Set(combined.map(p => p.roster_list)))];

  const root = document.getElementById("panel-root");
  root.innerHTML = `
    ${{provisionalBannerHtml()}}
    <div class="controls-bar">
      <div class="controls-row">
        <div class="pill-group">
          ${{isReserve ? reserveLists.map(rl => `<button type="button" class="pill ${{STATE.reserveFilter === rl ? "active" : ""}}" data-rl="${{esc(rl)}}">${{esc(rl)}} (${{rl === "All" ? combined.length : combined.filter(x => x.roster_list === rl).length}})</button>`).join("") : `<span style="font-weight:700;font-size:0.88rem;">Practice Squad (${{combined.length}} Players)</span>`}}
        </div>
        <div class="search-wrap" role="search">
          <input id="sec-search" class="search-input" type="text" placeholder="Filter by name, #, pos, college..." value="${{esc(STATE.search)}}">
        </div>
      </div>
    </div>
    ${{isMobileLayout() ? `
      <div class="m-card-list">
        ${{list.map(p => `
          <article class="m-player-card">
            <div class="m-card-top">
              <div class="m-card-left">
                <span class="jersey-badge ${{badgeCls}}">${{esc(p.jersey || "—")}}</span>
                <div>
                  <button type="button" class="player-btn" style="font-size:0.9rem;" data-player-key="${{esc(mode + ":" + p.name)}}">${{esc(p.name)}}</button>
                  <div style="display:flex;align-items:center;gap:5px;margin-top:2px;">
                    <span class="pos-tag">${{esc(p.pos)}}</span>
                    <span class="status-pill ${{isReserve ? "status-out" : "status-info"}}">${{esc(p.roster_list)}}</span>
                  </div>
                </div>
              </div>
            </div>
            <div class="m-card-meta">
              <span><strong data-term="HT" class="inline-tip">HT</strong> ${{esc(p.height)}}</span>
              <span><strong data-term="WT" class="inline-tip">WT</strong> ${{esc(p.weight)}} lb</span>
              <span><strong>Age</strong> ${{esc(p.age)}}</span>
              <span><strong data-term="EXP" class="inline-tip">EXP</strong> ${{esc(p.exp)}}</span>
              <span>${{esc(p.college)}}</span>
            </div>
          </article>
        `).join("")}}
      </div>
    ` : `
    <div class="table-card"><div class="table-scroll">
      <table>
        <thead><tr><th>#</th><th>Player</th><th>Pos</th><th>List</th><th>HT</th><th>WT</th><th>Age</th><th>Exp</th><th>College</th></tr></thead>
        <tbody>
          ${{list.map(p => `
            <tr>
              <td class="num"><span class="jersey-badge ${{badgeCls}}">${{esc(p.jersey || "—")}}</span></td>
              <td><button type="button" class="player-btn" data-player-key="${{esc(mode + ":" + p.name)}}">${{esc(p.name)}}</button></td>
              <td><span class="pos-tag">${{esc(p.pos)}}</span></td>
              <td><span class="status-pill ${{isReserve ? "status-out" : "status-info"}}">${{esc(p.roster_list)}}</span></td>
              <td class="num">${{esc(p.height)}}</td><td class="num">${{esc(p.weight)}}</td>
              <td class="num">${{esc(p.age)}}</td><td class="num">${{esc(p.exp)}}</td><td>${{esc(p.college)}}</td>
            </tr>
          `).join("")}}
        </tbody>
      </table>
    </div></div>
    `}}
  `;
  root.querySelectorAll("[data-rl]").forEach(btn => btn.addEventListener("click", () => {{
    STATE.reserveFilter = btn.getAttribute("data-rl"); renderReserveOrPsPanel(mode);
  }}));
  const inp = document.getElementById("sec-search");
  if (inp) {{
    inp.addEventListener("input", () => {{
      const pos = inp.selectionStart; STATE.search = inp.value; renderReserveOrPsPanel(mode);
      const inp2 = document.getElementById("sec-search");
      if (inp2) {{ inp2.focus(); inp2.setSelectionRange(pos, pos); }}
    }});
  }}
  bindPlayerButtons(root);
}}

function normNameJs(s) {{
  return String(s ?? "")
    .normalize("NFKD")
    .replace(/[\\u0300-\\u036f]/g, "")
    .toLowerCase()
    .replace(/\\b(jr|sr|ii|iii|iv|v)\\b\\.?/g, "")
    .replace(/[^a-z]/g, "");
}}

function shortSurnameJs(name) {{
  const cleaned = String(name || "")
    .replace(/\\s+(Jr\\.?|Sr\\.?|II|III|IV|V)$/i, "")
    .trim();
  const parts = cleaned.split(/\\s+/);
  return parts.length ? parts[parts.length - 1] : cleaned;
}}

function renderFieldDiagramHtml(unitName, starterSlots, formationKey, defScheme, activeMap, modalPrefix) {{
  const isOff = unitName === "Offense";
  const is34 = defScheme === "3-4";
  const byAbbr = new Map();
  starterSlots.forEach(s => {{
    const key = s.display_abbr || s.abbr;
    const starterAth = (s.athletes || []).find(a => a.is_projected_starter) || (s.athletes || [])[0];
    const act = starterAth ? activeMap.get(normNameJs(starterAth.name)) : null;
    byAbbr.set(key, {{
      slot: s,
      abbr: key,
      name: (act && act.name) || (starterAth && starterAth.name) || "TBD",
      jersey: (act && act.jersey) || "",
      status: (act && act.game_status) || "",
      prov: (act && act.provisional) || null,
      modalKey: act ? (modalPrefix + "active:" + act.name) : ""
    }});
  }});

  // Exact zero-overlap playbook coordinates on a 640x325 green turf field (LOS at y=58)
  let layout = [];
  let titleText = "";
  let legendText = "";

  if (isOff && formationKey === "21") {{
    titleText = "Starting 11 Alignment — 21 Personnel (2 WR · 1 TE · 1 RB · 1 FB)";
    legendText = "O = Offense (driving upfield ↑)";
    layout = [
      {{ key: "WR (X)", label: "WR-X", x: 58,  y: 86 }},
      {{ key: "LT",     label: "LT",   x: 184, y: 86 }},
      {{ key: "LG",     label: "LG",   x: 252, y: 86 }},
      {{ key: "C",      label: "C",    x: 320, y: 86 }},
      {{ key: "RG",     label: "RG",   x: 388, y: 86 }},
      {{ key: "RT",     label: "RT",   x: 456, y: 86 }},
      {{ key: "TE",     label: "TE",   x: 524, y: 90 }},
      {{ key: "WR (Z)", label: "WR-Z", x: 586, y: 126 }},
      {{ key: "QB",     label: "QB",   x: 320, y: 158 }},
      {{ key: "FB",     label: "FB",   x: 256, y: 230 }},
      {{ key: "RB",     label: "RB",   x: 364, y: 256 }}
    ];
  }} else if (isOff) {{
    titleText = "Starting 11 Alignment — 11 Personnel (3 WR · 1 TE · 1 RB)";
    legendText = "O = Offense (driving upfield ↑)";
    layout = [
      {{ key: "WR (X)",    label: "WR-X",  x: 54,  y: 86 }},
      {{ key: "WR (Slot)", label: "SLOT",  x: 118, y: 132 }},
      {{ key: "LT",        label: "LT",    x: 186, y: 86 }},
      {{ key: "LG",        label: "LG",    x: 253, y: 86 }},
      {{ key: "C",         label: "C",     x: 320, y: 86 }},
      {{ key: "RG",        label: "RG",    x: 387, y: 86 }},
      {{ key: "RT",        label: "RT",    x: 454, y: 86 }},
      {{ key: "TE",        label: "TE",    x: 522, y: 90 }},
      {{ key: "WR (Z)",    label: "WR-Z",  x: 586, y: 126 }},
      {{ key: "QB",        label: "QB",    x: 320, y: 182 }},
      {{ key: "RB",        label: "RB",    x: 320, y: 260 }}
    ];
  }} else if (is34 && formationKey === "nickel") {{
    titleText = "Starting 11 Alignment — Nickel 3-3-5 (3 DL · 3 LB · 3 CB · 2 S)";
    legendText = "X = Defense (facing offense ↑)";
    layout = [
      {{ key: "LCB",  label: "LCB",  x: 56,  y: 112 }},
      {{ key: "NB",   label: "NB",   x: 124, y: 146 }},
      {{ key: "LDE",  label: "LDE",  x: 222, y: 86 }},
      {{ key: "NT",   label: "NT",   x: 320, y: 86 }},
      {{ key: "RDE",  label: "RDE",  x: 418, y: 86 }},
      {{ key: "RCB",  label: "RCB",  x: 576, y: 112 }},
      {{ key: "WLB",  label: "WLB",  x: 196, y: 170 }},
      {{ key: "LILB", label: "LILB", x: 320, y: 170 }},
      {{ key: "RILB", label: "RILB", x: 444, y: 170 }},
      {{ key: "FS",   label: "FS",   x: 228, y: 254 }},
      {{ key: "SS",   label: "SS",   x: 412, y: 254 }}
    ];
  }} else if (is34) {{
    titleText = "Starting 11 Alignment — Base 3-4 Defense (3 DL · 4 LB · 2 CB · 2 S)";
    legendText = "X = Defense (facing offense ↑)";
    layout = [
      {{ key: "LCB",  label: "LCB",  x: 60,  y: 114 }},
      {{ key: "LDE",  label: "LDE",  x: 222, y: 86 }},
      {{ key: "NT",   label: "NT",   x: 320, y: 86 }},
      {{ key: "RDE",  label: "RDE",  x: 418, y: 86 }},
      {{ key: "RCB",  label: "RCB",  x: 580, y: 114 }},
      {{ key: "WLB",  label: "WLB",  x: 162, y: 166 }},
      {{ key: "LILB", label: "LILB", x: 268, y: 170 }},
      {{ key: "RILB", label: "RILB", x: 372, y: 170 }},
      {{ key: "SLB",  label: "SLB",  x: 478, y: 166 }},
      {{ key: "FS",   label: "FS",   x: 230, y: 254 }},
      {{ key: "SS",   label: "SS",   x: 410, y: 254 }}
    ];
  }} else if (formationKey === "nickel") {{
    titleText = "Starting 11 Alignment — Nickel 4-2-5 (4 DL · 2 LB · 3 CB · 2 S)";
    legendText = "X = Defense (facing offense ↑)";
    layout = [
      {{ key: "LCB", label: "LCB", x: 58,  y: 112 }},
      {{ key: "NB",  label: "NB",  x: 126, y: 146 }},
      {{ key: "LDE", label: "LDE", x: 192, y: 86 }},
      {{ key: "LDT", label: "LDT", x: 277, y: 86 }},
      {{ key: "RDT", label: "RDT", x: 363, y: 86 }},
      {{ key: "RDE", label: "RDE", x: 448, y: 86 }},
      {{ key: "RCB", label: "RCB", x: 576, y: 112 }},
      {{ key: "WLB", label: "WLB", x: 244, y: 170 }},
      {{ key: "MLB", label: "MLB", x: 396, y: 170 }},
      {{ key: "FS",  label: "FS",  x: 228, y: 254 }},
      {{ key: "SS",  label: "SS",  x: 412, y: 254 }}
    ];
  }} else {{
    titleText = "Starting 11 Alignment — Base 4-3 Defense (4 DL · 3 LB · 2 CB · 2 S)";
    legendText = "X = Defense (facing offense ↑)";
    layout = [
      {{ key: "LCB", label: "LCB", x: 64,  y: 114 }},
      {{ key: "LDE", label: "LDE", x: 186, y: 86 }},
      {{ key: "LDT", label: "LDT", x: 275, y: 86 }},
      {{ key: "RDT", label: "RDT", x: 365, y: 86 }},
      {{ key: "RDE", label: "RDE", x: 454, y: 86 }},
      {{ key: "RCB", label: "RCB", x: 576, y: 114 }},
      {{ key: "WLB", label: "WLB", x: 196, y: 168 }},
      {{ key: "MLB", label: "MLB", x: 320, y: 168 }},
      {{ key: "SLB", label: "SLB", x: 444, y: 168 }},
      {{ key: "FS",  label: "FS",  x: 230, y: 254 }},
      {{ key: "SS",  label: "SS",  x: 410, y: 254 }}
    ];
  }}

  // Alternating mowed green grass bands + crisp NFL yard lines & hash marks
  const stripes = [0, 1, 2, 3, 4, 5].map(i =>
    `<rect x="0" y="${{i * 55}}" width="640" height="55" fill="${{i % 2 === 0 ? "#1D6B35" : "#22783C"}}"/>`
  ).join("");

  const yardYs = [115, 170, 225, 280];
  const yardLines = yardYs.map(yy =>
    `<line x1="16" y1="${{yy}}" x2="624" y2="${{yy}}" stroke="rgba(255,255,255,0.22)" stroke-width="1.2"/>`
  ).join("");

  const hashes = [];
  for (let yy = 72; yy <= 312; yy += 11) {{
    hashes.push(
      `<line x1="252" y1="${{yy}}" x2="260" y2="${{yy}}" stroke="rgba(255,255,255,0.26)" stroke-width="1.1"/>` +
      `<line x1="380" y1="${{yy}}" x2="388" y2="${{yy}}" stroke="rgba(255,255,255,0.26)" stroke-width="1.1"/>`
    );
  }}

  const markersHtml = layout.map(pos => {{
    const info = byAbbr.get(pos.key) || {{ name: "TBD", jersey: "", status: "", prov: null, modalKey: "" }};
    const surname = shortSurnameJs(info.name);
    const numStr = info.jersey ? `#${{info.jersey}}` : "";
    const isQ = info.status === "Questionable" || info.status === "Doubtful";
    const isProv = Boolean(info.prov);
    const titleTip = `${{numStr ? numStr + " " : ""}}${{info.name}} — ${{pos.key}}${{info.status ? " (" + info.status + ")" : ""}}`;
    const clickAttr = info.modalKey ? `data-player-key="${{esc(info.modalKey)}}"` : "";

    let shapeSvg = "";
    if (isOff) {{
      const isCenter = pos.key === "C";
      shapeSvg = `
        <circle class="fp-ring" cx="${{pos.x}}" cy="${{pos.y}}" r="16" fill="#AA0000" stroke="${{isCenter ? "#F5D073" : "#FFFFFF"}}" stroke-width="${{isCenter ? "3.2" : "2.8"}}"/>
        <text x="${{pos.x}}" y="${{pos.y + 4}}" text-anchor="middle" fill="#FFFFFF" font-size="11" font-weight="800" font-family="system-ui,sans-serif">${{esc(numStr || "O")}}</text>
      `;
    }} else {{
      shapeSvg = `
        <circle class="fp-ring" cx="${{pos.x}}" cy="${{pos.y}}" r="15.5" fill="rgba(12, 22, 16, 0.72)" stroke="#E5C878" stroke-width="2.1"/>
        <line x1="${{pos.x - 8}}" y1="${{pos.y - 8}}" x2="${{pos.x + 8}}" y2="${{pos.y + 8}}" stroke="#FFFFFF" stroke-width="3.2" stroke-linecap="round"/>
        <line x1="${{pos.x + 8}}" y1="${{pos.y - 8}}" x2="${{pos.x - 8}}" y2="${{pos.y + 8}}" stroke="#FFFFFF" stroke-width="3.2" stroke-linecap="round"/>
      `;
    }}

    const qDot = (isQ || isProv) ? `
      <circle cx="${{pos.x + 14}}" cy="${{pos.y - 13}}" r="6.5" fill="#F59E0B" stroke="#1A1A1E" stroke-width="1.2"/>
      <text x="${{pos.x + 14}}" y="${{pos.y - 9.5}}" text-anchor="middle" fill="#1A1404" font-size="8.5" font-weight="900" font-family="system-ui,sans-serif">${{isProv ? "*" : "Q"}}</text>
    ` : "";

    const line1 = isOff ? pos.label : `${{pos.label}}${{numStr ? " " + numStr : ""}}`;
    const boxW = Math.max(54, Math.min(82, Math.max(line1.length, surname.length) * 6.2 + 12));
    const boxX = Math.max(4, Math.min(636 - boxW, pos.x - boxW / 2));
    const textX = boxX + boxW / 2;

    return `
      <g class="field-player" ${{clickAttr}}>
        <title>${{esc(titleTip)}}</title>
        ${{shapeSvg}}
        ${{qDot}}
        <rect x="${{boxX.toFixed(1)}}" y="${{pos.y + 19}}" width="${{boxW.toFixed(1)}}" height="27" rx="5" fill="rgba(10, 26, 15, 0.80)" stroke="rgba(255,255,255,0.18)" stroke-width="0.9"/>
        <text x="${{textX.toFixed(1)}}" y="${{pos.y + 30.5}}" text-anchor="middle" fill="#FFE28A" font-size="9.2" font-weight="800" font-family="system-ui,sans-serif">${{esc(line1)}}</text>
        <text x="${{textX.toFixed(1)}}" y="${{pos.y + 42}}" text-anchor="middle" fill="#FFFFFF" font-size="10" font-weight="700" font-family="system-ui,sans-serif">${{esc(surname)}}</text>
      </g>
    `;
  }}).join("");

  return `
    <div class="field-section">
      <div class="field-head">
        <span>${{esc(titleText)}}</span>
        <span class="field-head-sub">${{esc(legendText)}} · Click any player for bio</span>
      </div>
      <svg class="field-svg" viewBox="0 0 640 325" role="img" aria-label="${{esc(titleText)}}">
        ${{stripes}}
        <rect x="8" y="8" width="624" height="309" rx="6" fill="none" stroke="rgba(255,255,255,0.42)" stroke-width="2"/>
        ${{yardLines}}
        ${{hashes.join("")}}
        <text x="26" y="174" fill="rgba(255,255,255,0.20)" font-size="16" font-weight="900" font-family="system-ui,sans-serif">30</text>
        <text x="594" y="174" fill="rgba(255,255,255,0.20)" font-size="16" font-weight="900" font-family="system-ui,sans-serif">30</text>
        <text x="26" y="284" fill="rgba(255,255,255,0.20)" font-size="16" font-weight="900" font-family="system-ui,sans-serif">20</text>
        <text x="594" y="284" fill="rgba(255,255,255,0.20)" font-size="16" font-weight="900" font-family="system-ui,sans-serif">20</text>
        <line x1="10" y1="58" x2="630" y2="58" stroke="#60A5FA" stroke-width="2.6" stroke-dasharray="7 5"/>
        <rect x="195" y="18" width="250" height="24" rx="12" fill="rgba(10, 26, 15, 0.72)" stroke="rgba(255,255,255,0.28)" stroke-width="1"/>
        <text x="320" y="34" text-anchor="middle" fill="#F8FAFC" font-size="10.2" font-weight="800" letter-spacing="0.8" font-family="system-ui,sans-serif">
          ${{isOff ? "▲  LINE OF SCRIMMAGE · OFFENSE DRIVING UP  ▲" : "▲  LINE OF SCRIMMAGE · DEFENSE FACING OFFENSE  ▲"}}
        </text>
        ${{isOff ? `<ellipse cx="320" cy="58" rx="6.5" ry="4" fill="#8B4513" stroke="#FFFFFF" stroke-width="1.1"/>` : ""}}
        ${{markersHtml}}
      </svg>
    </div>
  `;
}}

function buildDepthBoardHtml(cfg) {{
  const units = cfg.units || [];
  const activeMap = new Map();
  (cfg.active || []).forEach(p => activeMap.set(normNameJs(p.name), p));
  const irMap = new Map();
  [...(cfg.ir || []), ...(cfg.other || [])].forEach(p => irMap.set(normNameJs(p.name), p));
  const psMap = new Map();
  (cfg.ps || []).forEach(p => psMap.set(normNameJs(p.name), p));
  const mPref = cfg.modalPrefix || "";

  function renderSlotRow(s, allowStarterHighlight) {{
    return `
      <div class="depth-slot">
        <div class="depth-pos" title="${{esc(s.name || s.abbr)}}">${{esc(s.display_abbr || s.abbr)}}</div>
        <div class="depth-players">
          ${{s.athletes.map(a => {{
            const nk = normNameJs(a.name);
            const act = activeMap.get(nk);
            const irp = !act ? irMap.get(nk) : null;
            const psp = !act && !irp ? psMap.get(nk) : null;
            const dispName = (act && act.name) || (irp && irp.name) || (psp && psp.name) || a.name;
            const jersey = (act && act.jersey) || (irp && irp.jersey) || (psp && psp.jersey) || "";
            const numHtml = jersey ? `<span class="depth-num">#${{esc(jersey)}}</span>` : "";
            const modalKey = act ? (mPref + "active:" + act.name) : (irp ? (mPref + "reserve:" + irp.name) : (psp ? (mPref + "ps:" + psp.name) : ""));

            const prov = act && act.provisional ? act.provisional : null;
            const provBase = prov ? String(prov.badge || "").replace(/\\*+$/, "").toUpperCase() : "";
            const isProvOut = ["OUT", "IR", "PUP", "WAIVED", "RELEASED", "SUSPENDED"].includes(provBase);
            const gs = (act && act.game_status) || "";
            const isOut = Boolean(act && (gs === "Out" || isProvOut));
            const isIr = Boolean(irp);
            const isPs = Boolean(psp);
            const isStarter = Boolean(allowStarterHighlight && a.is_projected_starter && act && !isOut);

            let cls = "depth-chip";
            if (isStarter) cls += " d1";
            if (isOut) cls += " is-out";
            if (prov) cls += " is-prov";
            if (isIr) cls += " ir";

            let badgeHtml = "";
            if (prov) {{
              badgeHtml = `<span class="status-pill status-prov depth-badge" title="${{esc(prov.note || "")}}">${{esc(prov.badge)}}</span>`;
            }} else if (gs === "Out") {{
              badgeHtml = `<span class="status-pill status-out depth-badge">OUT</span>`;
            }} else if (gs === "Doubtful") {{
              badgeHtml = `<span class="status-pill status-out depth-badge">DOUBTFUL</span>`;
            }} else if (gs === "Questionable") {{
              badgeHtml = `<span class="status-pill status-warn depth-badge">QUESTIONABLE</span>`;
            }} else if (isPs) {{
              badgeHtml = `<span class="status-pill status-info depth-badge">PS</span>`;
            }} else if (isIr) {{
              const rl = irp.roster_list && irp.roster_list.includes("PUP") ? "PUP" : "IR";
              badgeHtml = `<span class="status-pill status-out depth-badge">${{rl}}</span>`;
            }}

            if (modalKey) {{
              return `<button type="button" class="${{cls}}" data-player-key="${{esc(modalKey)}}">${{numHtml}}<span class="depth-name">${{esc(dispName)}}</span>${{badgeHtml}}</button>`;
            }}
            return `<span class="${{cls}}">${{numHtml}}<span class="depth-name">${{esc(dispName)}}</span>${{badgeHtml}}</span>`;
          }}).join("")}}
        </div>
      </div>
    `;
  }}

  const mainUnits = units.filter(u => u.unit === "Offense" || u.unit === "Defense");
  const stUnits = units.filter(u => u.unit !== "Offense" && u.unit !== "Defense");

  const mainCardsHtml = mainUnits.map(u => {{
    const isOff = u.unit === "Offense";
    const defScheme = u.def_scheme || "4-3";
    let starterSlots = u.slots || [];
    let subSlots = [];
    let subLabel = "";
    let headRight = "";
    let formationKey = "";

    if (isOff) {{
      const can21 = Boolean(u.has_avail_fb);
      formationKey = can21 && cfg.offForm === "21" ? "21" : "11";
      if (formationKey === "21") {{
        starterSlots = u.slots.filter(s => s.package_role !== "slot_wr");
        subSlots = u.slots.filter(s => s.package_role === "slot_wr");
        subLabel = "Sub-Package · 11 Personnel (3rd WR / Slot)";
      }} else {{
        starterSlots = u.slots.filter(s => s.package_role !== "fb_21");
        subSlots = u.slots.filter(s => s.package_role === "fb_21");
        subLabel = "Sub-Package · 21 Personnel (Replaces Slot WR)";
      }}
      headRight = `
        <div style="display:flex;align-items:center;gap:8px;flex-wrap:wrap;">
          <span class="g-cnt">${{starterSlots.length}} Starters</span>
          ${{can21 ? `
            <div class="depth-form-toggle" role="group" aria-label="Offense Formation">
              <button type="button" class="depth-form-btn ${{formationKey === "11" ? "active" : ""}}" data-${{cfg.attrPrefix}}off-form="11" title="11 Personnel: 3 WR, 1 TE, 1 RB">11 Pers. (3WR)</button>
              <button type="button" class="depth-form-btn ${{formationKey === "21" ? "active" : ""}}" data-${{cfg.attrPrefix}}off-form="21" title="21 Personnel: 2 WR, 1 TE, 1 RB, 1 FB">21 Pers. (FB)</button>
            </div>
          ` : `<span style="font-size:0.73rem;color:var(--text-muted);font-weight:700;">11 Pers. (3WR · 1TE)</span>`}}
        </div>
      `;
    }} else {{
      const canNickel = Boolean(u.has_avail_nb);
      formationKey = canNickel && cfg.defForm === "nickel" ? "nickel" : "base";
      const baseLbl = defScheme === "3-4" ? "Base 3-4" : "Base 4-3";
      const nickLbl = defScheme === "3-4" ? "Nickel 3-3-5" : "Nickel 4-2-5";
      if (formationKey === "nickel") {{
        starterSlots = u.slots.filter(s => s.package_role !== "slb_base");
        subSlots = u.slots.filter(s => s.package_role === "slb_base");
        subLabel = `Sub-Package · ${{baseLbl}} (Outside/Strong LB)`;
      }} else {{
        starterSlots = u.slots.filter(s => s.package_role !== "nb_nickel");
        subSlots = u.slots.filter(s => s.package_role === "nb_nickel");
        subLabel = `Sub-Package · ${{nickLbl}} (Replaces SLB)`;
      }}
      headRight = `
        <div style="display:flex;align-items:center;gap:8px;flex-wrap:wrap;">
          <span class="g-cnt">${{starterSlots.length}} Starters</span>
          ${{canNickel ? `
            <div class="depth-form-toggle" role="group" aria-label="Defense Formation">
              <button type="button" class="depth-form-btn ${{formationKey === "base" ? "active" : ""}}" data-${{cfg.attrPrefix}}def-form="base">${{baseLbl}}</button>
              <button type="button" class="depth-form-btn ${{formationKey === "nickel" ? "active" : ""}}" data-${{cfg.attrPrefix}}def-form="nickel">${{nickLbl}}</button>
            </div>
          ` : `<span style="font-size:0.73rem;color:var(--text-muted);font-weight:700;">${{baseLbl}}</span>`}}
        </div>
      `;
    }}

    return `
      <div class="group-card">
        <div class="group-head">
          <span>${{esc(cfg.teamPrefix ? cfg.teamPrefix + " " + u.unit : u.unit)}}</span>
          ${{headRight}}
        </div>
        <div>
          ${{starterSlots.map(s => renderSlotRow(s, true)).join("")}}
          ${{subSlots.length ? `
            <div class="depth-sub-divider">
              <span>${{esc(subLabel)}}</span>
              <span>Not counted in Starting 11</span>
            </div>
            ${{subSlots.map(s => renderSlotRow(s, false)).join("")}}
          ` : ""}}
        </div>
        ${{renderFieldDiagramHtml(u.unit, starterSlots, formationKey, defScheme, activeMap, mPref)}}
      </div>
    `;
  }}).join("");

  const stCardsHtml = stUnits.map(u => `
    <div class="group-card depth-st-card">
      <div class="group-head">
        <span>${{esc(cfg.teamPrefix ? cfg.teamPrefix + " " + u.unit : u.unit)}}</span>
        <span class="g-cnt">${{(u.slots || []).length}} Roles</span>
      </div>
      <div class="depth-st-grid">
        ${{(u.slots || []).map(s => renderSlotRow(s, true)).join("")}}
      </div>
    </div>
  `).join("");

  const legendHtml = `
    <div class="depth-legend">
      <span style="display:inline-flex;align-items:center;gap:5px;"><span class="depth-chip d1" style="cursor:default;pointer-events:none;"><span class="depth-num">#13</span><span class="depth-name">Projected Starter</span></span> 11 Offense (O) · 11 Defense (X) — next healthy player promoted when starter is Out</span>
      <span style="display:inline-flex;align-items:center;gap:5px;"><span class="status-pill status-out">OUT</span> Moved to back (not starting)</span>
      <span style="display:inline-flex;align-items:center;gap:5px;"><span class="status-pill status-warn">QUESTIONABLE</span> Game-time decision</span>
      <span style="display:inline-flex;align-items:center;gap:5px;"><span class="depth-chip ir" style="cursor:default;pointer-events:none;"><span class="depth-num">#1</span><span class="depth-name">Name</span><span class="status-pill status-out depth-badge">IR</span></span> Reserve / Injured</span>
      <span style="flex-basis:100%;font-size:0.74rem;color:var(--text-muted);">
        Projected order via ESPN Depth Chart (adjusted for OUT players &amp; 11-starter alignments)${{cfg.clubDepthUrl ? ` · <a href="${{esc(cfg.clubDepthUrl)}}" target="_blank" rel="noopener noreferrer" style="color:var(--scarlet);font-weight:700;text-decoration:none;">Compare official club chart →</a>` : ""}}
      </span>
    </div>
  `;

  return legendHtml + `<div class="depth-grid">${{mainCardsHtml}}</div>` + stCardsHtml;
}}

function renderDepthPanel() {{
  const units = ROSTER_DATA.depth_chart || [];
  const root = document.getElementById("panel-root");
  if (!units.length) {{
    root.innerHTML = `<div class="table-card"><div class="empty-state">Depth chart data is currently unavailable.</div></div>`;
    return;
  }}

  root.innerHTML = provisionalBannerHtml() + buildDepthBoardHtml({{
    units,
    active: ROSTER_DATA.active,
    ir: ROSTER_DATA.injured_reserve,
    other: ROSTER_DATA.reserve_other,
    ps: ROSTER_DATA.practice_squad,
    offForm: STATE.offFormation,
    defForm: STATE.defFormation,
    attrPrefix: "",
    modalPrefix: "",
    teamPrefix: "",
    clubDepthUrl: "https://www.49ers.com/team/depth-chart"
  }});

  root.querySelectorAll("[data-off-form]").forEach(btn => btn.addEventListener("click", () => {{
    STATE.offFormation = btn.getAttribute("data-off-form");
    renderDepthPanel();
  }}));
  root.querySelectorAll("[data-def-form]").forEach(btn => btn.addEventListener("click", () => {{
    STATE.defFormation = btn.getAttribute("data-def-form");
    renderDepthPanel();
  }}));
  bindPlayerButtons(root);
}}

function renderOpponentPanel() {{
  const opp = ROSTER_DATA.next_opponent;
  const root = document.getElementById("panel-root");
  if (!opp || !(opp.depth_chart || []).length) {{
    root.innerHTML = `<div class="table-card"><div class="empty-state">No upcoming 49ers opponent is currently scheduled.</div></div>`;
    return;
  }}

  const v = opp.venue || {{}};
  const ch = opp.channels || {{ display: "TBD" }};
  const injRows = opp.injuries || [];
  const irSum = opp.ir_summary || [];
  const injDays = opp.injury_days || ["Wed", "Thu", "Fri"];
  const hasPrac = Boolean(opp.injury_has_practice);
  const outCount = opp.out_count || 0;
  const qCount = opp.questionable_count || 0;
  const irCount = (opp.injured_reserve || []).length + (opp.reserve_other || []).length;

  const headerHtml = `
    <div class="sf-futures-bar">
      <div style="display:flex;align-items:center;gap:12px;">
        ${{teamLogo(opp.abbr, "tlogo-lg")}}
        <div>
          <div style="display:flex;align-items:center;gap:8px;flex-wrap:wrap;">
            <span class="status-pill status-out">NEXT OPPONENT · WEEK ${{esc(opp.week)}}</span>
            <strong style="font-size:1.06rem;">${{esc(opp.name)}} (${{esc(opp.record)}})</strong>
            ${{opp.seed ? `<span class="seed-badge wc">#${{opp.seed}} Seed</span>` : ""}}
          </div>
          <div style="font-size:0.78rem;color:var(--text-muted);margin-top:3px;">
            <strong>${{esc(opp.short_name)}}</strong> · ${{esc(opp.kickoff_pt)}} · ${{esc(v.name || "")}}${{v.location ? " (" + esc(v.location) + ")" : ""}} · ${{esc(ch.display || "TBD")}}${{opp.head_coach ? " · HC: " + esc(opp.head_coach) : ""}}
          </div>
          <div style="font-size:0.73rem;color:var(--text-muted);margin-top:2px;">
            Auto-advances to <strong>${{esc(opp.next_after_label)}}</strong> once Week ${{esc(opp.week)}} is completed.
          </div>
        </div>
      </div>
      <div class="sf-fut-metrics">
        <div class="sf-fut-item"><span class="sf-fut-k">Line</span><span class="sf-fut-v">${{esc(opp.spread_details || "TBD")}}</span></div>
        <div class="sf-fut-item"><span class="sf-fut-k">Over / Under</span><span class="sf-fut-v">${{opp.over_under != null ? opp.over_under : "TBD"}}</span></div>
        <div class="sf-fut-item"><span class="sf-fut-k">Roster</span><span class="sf-fut-v">${{(opp.active || []).length}} Act · ${{irCount}} IR</span></div>
        <div class="sf-fut-item"><span class="sf-fut-k">Weekly Report</span><span class="sf-fut-v" style="color:var(--out-fg);">${{injRows.length}} Listed · ${{outCount}} Out · ${{qCount}} Q</span></div>
      </div>
    </div>
  `;

  const injHtml = (injRows.length || irSum.length) ? `
    <div class="table-card" style="margin-bottom:16px;">
      <div class="group-head">
        <span>${{esc(opp.name)}} — ${{esc(opp.injury_source_label || "Official Weekly Injury Report")}}</span>
        <span style="display:inline-flex;align-items:center;gap:10px;flex-wrap:wrap;">
          <span class="g-cnt">${{injRows.length}} Listed · ${{outCount}} Out · ${{qCount}} Q</span>
          ${{opp.club_injury_url ? `<a href="${{esc(opp.club_injury_url)}}" target="_blank" rel="noopener noreferrer" style="font-size:0.75rem;color:var(--scarlet);font-weight:700;text-decoration:none;">Official Report →</a>` : ""}}
        </span>
      </div>
      ${{injRows.length ? (isMobileLayout() ? `
        <div class="m-card-list" style="padding:10px;">
          ${{injRows.map(ir => {{
            const isNonAct = (ir.roster_list || "Active") !== "Active";
            const stPill = ir.game_status === "Out" ? `<span class="status-pill status-out">OUT</span>`
              : ir.game_status === "Doubtful" ? `<span class="status-pill status-out">DOUBTFUL</span>`
              : ir.game_status === "Questionable" ? `<span class="status-pill status-warn">QUESTIONABLE</span>`
              : `<span class="inline-tip" data-term="No game designation" style="color:var(--text-muted);font-size:0.74rem;">No game designation</span>`;
            const prac = ir.practice || [];
            return `
              <article class="m-player-card" style="box-shadow:none;">
                <div class="m-card-top">
                  <div class="m-card-left">
                    <span class="jersey-badge ${{isNonAct ? "reserve" : ""}}">${{esc(ir.jersey || "—")}}</span>
                    <div>
                      ${{ir.modal_key ? `<button type="button" class="player-btn" data-player-key="${{esc(ir.modal_key)}}">${{esc(ir.name)}}</button>` : `<strong>${{esc(ir.name)}}</strong>`}}
                      <div style="display:flex;align-items:center;gap:5px;margin-top:2px;">
                        <span class="pos-tag">${{esc(ir.pos)}}</span>
                        ${{ir.depth_slot ? `<span class="role-tag">${{esc(ir.depth_slot)}}</span>` : `<span class="unit-tag">${{esc(ir.roster_list)}}</span>`}}
                      </div>
                    </div>
                  </div>
                  <div style="flex-shrink:0;">${{stPill}}</div>
                </div>
                <div style="font-size:0.8rem;color:var(--text);"><strong>Injury:</strong> ${{esc(ir.injury)}}</div>
                ${{hasPrac ? `
                  <div class="m-prac-row">
                    <span>${{esc(injDays[0] || "Wed")}}: ${{pracPill(prac[0])}}</span>
                    <span>${{esc(injDays[1] || "Thu")}}: ${{pracPill(prac[1])}}</span>
                    <span>${{esc(injDays[2] || "Fri")}}: ${{pracPill(prac[2])}}</span>
                  </div>
                ` : ""}}
              </article>
            `;
          }}).join("")}}
        </div>
      ` : `
      <div class="table-scroll">
        <table>
          <thead><tr>
            <th>#</th><th>Player</th><th>Pos</th><th>Depth / List</th><th>Injury</th>
            ${{hasPrac ? `<th>${{esc(injDays[0] || "Wed")}}</th><th>${{esc(injDays[1] || "Thu")}}</th><th>${{esc(injDays[2] || "Fri")}}</th>` : ""}}
            <th>Game Status</th>
          </tr></thead>
          <tbody>
            ${{injRows.map(ir => {{
              const isNonAct = (ir.roster_list || "Active") !== "Active";
              const stPill = ir.game_status === "Out" ? `<span class="status-pill status-out">OUT</span>`
                : ir.game_status === "Doubtful" ? `<span class="status-pill status-out">DOUBTFUL</span>`
                : ir.game_status === "Questionable" ? `<span class="status-pill status-warn">QUESTIONABLE</span>`
                : `<span class="inline-tip" data-term="No game designation" style="color:var(--text-muted);font-size:0.78rem;">No game designation</span>`;
              const prac = ir.practice || [];
              return `
                <tr>
                  <td class="num"><span class="jersey-badge ${{isNonAct ? "reserve" : ""}}">${{esc(ir.jersey || "—")}}</span></td>
                  <td>${{ir.modal_key ? `<button type="button" class="player-btn" data-player-key="${{esc(ir.modal_key)}}">${{esc(ir.name)}}</button>` : `<strong>${{esc(ir.name)}}</strong>`}}</td>
                  <td><span class="pos-tag">${{esc(ir.pos)}}</span></td>
                  <td>${{ir.depth_slot ? `<span class="role-tag">${{esc(ir.depth_slot)}}</span>` : `<span class="unit-tag">${{esc(ir.roster_list)}}</span>`}}</td>
                  <td>${{esc(ir.injury)}}</td>
                  ${{hasPrac ? `<td>${{pracPill(prac[0])}}</td><td>${{pracPill(prac[1])}}</td><td>${{pracPill(prac[2])}}</td>` : ""}}
                  <td>${{stPill}}</td>
                </tr>
              `;
            }}).join("")}}
          </tbody>
        </table>
      </div>
      `) : `<div class="empty-state" style="padding:14px;">No players listed on the official weekly injury report.</div>`}}
      ${{irSum.length ? `
        <div style="padding:10px 14px;background:var(--surface-2);border-top:1px solid var(--border);display:flex;flex-wrap:wrap;align-items:center;gap:6px;">
          <span style="font-size:0.74rem;font-weight:800;text-transform:uppercase;color:var(--text-muted);margin-right:4px;">Injured Reserve / Reserve (${{irSum.length}}):</span>
          ${{irSum.map(x => `
            <button type="button" class="depth-chip ir" data-player-key="${{esc(x.modal_key)}}" title="${{esc(x.roster_list + (x.injury ? " · " + x.injury : ""))}}">
              ${{x.jersey ? `<span class="depth-num">#${{esc(x.jersey)}}</span>` : ""}}
              <span class="depth-name">${{esc(x.name)}}</span>
              <span class="unit-tag">${{esc(x.pos)}}</span>
            </button>
          `).join("")}}
        </div>
      ` : ""}}
    </div>
  ` : "";

  root.innerHTML = headerHtml + injHtml + buildDepthBoardHtml({{
    units: opp.depth_chart,
    active: opp.active,
    ir: opp.injured_reserve,
    other: opp.reserve_other,
    ps: opp.practice_squad,
    offForm: STATE.oppOffFormation,
    defForm: STATE.oppDefFormation,
    attrPrefix: "opp-",
    modalPrefix: "opp_",
    teamPrefix: opp.abbr,
    clubDepthUrl: opp.club_depth_url || ""
  }});

  root.querySelectorAll("[data-opp-off-form]").forEach(btn => btn.addEventListener("click", () => {{
    STATE.oppOffFormation = btn.getAttribute("data-opp-off-form");
    renderOpponentPanel();
  }}));
  root.querySelectorAll("[data-opp-def-form]").forEach(btn => btn.addEventListener("click", () => {{
    STATE.oppDefFormation = btn.getAttribute("data-opp-def-form");
    renderOpponentPanel();
  }}));
  bindPlayerButtons(root);
}}

function pracPill(v) {{
  const u = (v || "").trim().toUpperCase();
  if (u === "DNP") return `<span class="prac-dnp">DNP</span>`;
  if (u === "LP") return `<span class="prac-lp">LP</span>`;
  if (u === "FP") return `<span class="prac-fp">FP</span>`;
  return `<span style="color:var(--text-muted);">—</span>`;
}}

function getAllRosterEntries() {{
  const out = [];
  const seen = new Set();
  const addList = (arr, listKey, badgeCls) => {{
    (arr || []).forEach(p => {{
      const nk = normNameJs(p.name);
      if (seen.has(nk)) return;
      seen.add(nk);
      const baseName = p.name.replace(/\\s+(Jr\\.?|Sr\\.?|II|III|IV|V)$/i, "").trim();
      out.push({{ p, nk, listKey, badgeCls, modalKey: listKey + ":" + p.name, baseName }});
    }});
  }};
  addList(ROSTER_DATA.active, "active", "");
  addList([...ROSTER_DATA.injured_reserve, ...ROSTER_DATA.reserve_other], "reserve", "reserve");
  addList(ROSTER_DATA.practice_squad, "ps", "ps");
  out.sort((a, b) => b.p.name.length - a.p.name.length);
  return out;
}}

const ALL_ROSTER_ENTRIES = getAllRosterEntries();
const ROSTER_ENTRY_BY_NORM = new Map(ALL_ROSTER_ENTRIES.map(e => [e.nk, e]));

function escapeRegexJs(s) {{
  return s.replace(/[.*+?^${{}}()|[\\]\\\\]/g, "\\\\$&");
}}

function foldAccentsJs(s) {{
  return String(s || "").normalize("NFKD").replace(/[\\u0300-\\u036f]/g, "");
}}

const PLAYER_ALIASES_JS = {{
  dominickpuni: ["Dom Puni"],
  christianmccaffrey: ["CMC"]
}};

function findMentionedPlayers(text) {{
  const rawTxt = String(text || "");
  if (!rawTxt) return [];
  const foldedTxt = foldAccentsJs(rawTxt);
  const found = [];
  const seen = new Set();
  for (const entry of ALL_ROSTER_ENTRIES) {{
    const variants = [];
    variants.push(foldAccentsJs(entry.p.name));
    if (entry.baseName !== entry.p.name) variants.push(foldAccentsJs(entry.baseName));
    const extras = PLAYER_ALIASES_JS[entry.nk] || [];
    extras.forEach(x => variants.push(x));
    for (const v of variants) {{
      if (v.length < 3) continue;
      const re = new RegExp("\\\\b" + escapeRegexJs(v) + "\\\\b", v === "CMC" ? "" : "i");
      if (re.test(foldedTxt)) {{
        if (!seen.has(entry.nk)) {{
          seen.add(entry.nk);
          found.push(entry);
        }}
        break;
      }}
    }}
  }}
  return found;
}}

function decoratePlayerNumbersHtml(text) {{
  let work = esc(text);
  const tokens = [];
  for (const entry of ALL_ROSTER_ENTRIES) {{
    if (!entry.p.jersey) continue;
    const variants = entry.baseName !== entry.p.name ? [entry.p.name, entry.baseName] : [entry.p.name];
    for (const v of variants) {{
      if (v.length < 5) continue;
      const ev = esc(v);
      const re = new RegExp("\\\\b(" + escapeRegexJs(ev) + ")\\\\b", "g");
      if (re.test(work)) {{
        work = work.replace(re, (m) => {{
          const idx = tokens.length;
          tokens.push(
            `<span class="depth-num" style="margin-right:4px;vertical-align:baseline;">#${{esc(entry.p.jersey)}}</span><button type="button" class="player-btn" data-player-key="${{esc(entry.modalKey)}}">${{m}}</button>`
          );
          return `@@PLR_${{idx}}@@`;
        }});
        break;
      }}
    }}
  }}
  return work.replace(/@@PLR_(\\d+)@@/g, (_, i) => tokens[Number(i)] || "");
}}

function renderInjuriesPanel() {{
  const rep = ROSTER_DATA.injury_report || {{ days: ["Wed", "Thu", "Fri"], players: [] }};
  const days = rep.days || ["Wed", "Thu", "Fri"];
  const root = document.getElementById("panel-root");
  if (!rep.players.length) {{
    root.innerHTML = `<div class="table-card"><div class="empty-state">No players currently listed on the official 49ers.com injury report.</div></div>`;
    return;
  }}
  const injBodyHtml = isMobileLayout() ? `
    <div class="m-card-list">
      ${{rep.players.map(ip => {{
        const entry = ROSTER_ENTRY_BY_NORM.get(normNameJs(ip.name));
        const p = entry ? entry.p : null;
        const isAct = Boolean(entry && entry.listKey === "active");
        const jersey = (p && p.jersey) || "—";
        const badgeCls = entry ? entry.badgeCls : "reserve";
        const gs = ip.game_status || (p ? p.game_status : "");
        const gsHtml = (p && p.provisional)
          ? `<span class="status-pill status-prov" title="${{esc(p.provisional.note)}}">${{esc(p.provisional.badge)}} PROVISIONAL</span>`
          : gs === "Out" ? `<span class="status-pill status-out">OUT</span>`
          : gs === "Doubtful" ? `<span class="status-pill status-out">DOUBTFUL</span>`
          : gs === "Questionable" ? `<span class="status-pill status-warn">QUESTIONABLE</span>${{!isAct ? `<div class="unit-tag inline-tip" data-term="Requires activation" style="margin-top:2px;">Requires activation</div>` : ""}}`
          : `<span class="inline-tip" data-term="No game designation" style="color:var(--text-muted);font-size:0.74rem;">No game designation</span>`;
        const nameHtml = entry
          ? `<button type="button" class="player-btn" style="font-size:0.9rem;" data-player-key="${{esc(entry.modalKey)}}">${{esc(p.name)}}</button>`
          : `<strong>${{esc(ip.name)}}</strong>`;
        return `
          <article class="m-player-card">
            <div class="m-card-top">
              <div class="m-card-left">
                <span class="jersey-badge ${{badgeCls}}">${{esc(jersey)}}</span>
                <div>
                  ${{nameHtml}}
                  <div style="display:flex;align-items:center;gap:5px;margin-top:2px;">
                    <span class="pos-tag">${{esc(ip.pos)}}</span>
                    ${{!isAct ? `<span class="unit-tag">(${{esc((p && p.roster_list) || "Reserve")}})</span>` : ""}}
                  </div>
                </div>
              </div>
              <div style="text-align:right;flex-shrink:0;">${{gsHtml}}</div>
            </div>
            <div style="font-size:0.8rem;"><strong>Injury:</strong> ${{esc(ip.injury)}}</div>
            <div class="m-prac-row">
              <span>${{esc(days[0] || "Wed")}}: ${{pracPill(ip.practice[0])}}</span>
              <span>${{esc(days[1] || "Thu")}}: ${{pracPill(ip.practice[1])}}</span>
              <span>${{esc(days[2] || "Fri")}}: ${{pracPill(ip.practice[2])}}</span>
            </div>
          </article>
        `;
      }}).join("")}}
    </div>
  ` : `
    <div class="table-card"><div class="table-scroll">
      <table>
        <thead><tr>
          <th>#</th><th>Player</th><th>Pos</th><th>Injury</th>
          <th>${{esc(days[0] || "Day 1")}}</th><th>${{esc(days[1] || "Day 2")}}</th><th>${{esc(days[2] || "Day 3")}}</th>
          <th>Game Status</th>
        </tr></thead>
        <tbody>
          ${{rep.players.map(ip => {{
            const entry = ROSTER_ENTRY_BY_NORM.get(normNameJs(ip.name));
            const p = entry ? entry.p : null;
            const isAct = Boolean(entry && entry.listKey === "active");
            const jersey = (p && p.jersey) || "—";
            const badgeCls = entry ? entry.badgeCls : "reserve";
            const gs = ip.game_status || (p ? p.game_status : "");
            const gsHtml = (p && p.provisional)
              ? `<span class="status-pill status-prov" title="${{esc(p.provisional.note)}}">${{esc(p.provisional.badge)}} PROVISIONAL</span>`
              : gs === "Out" ? `<span class="status-pill status-out">OUT</span>`
              : gs === "Doubtful" ? `<span class="status-pill status-out">DOUBTFUL</span>`
              : gs === "Questionable" ? `<span class="status-pill status-warn">QUESTIONABLE</span>${{!isAct ? `<div class="unit-tag inline-tip" data-term="Requires activation" style="margin-top:2px;">Requires activation</div>` : ""}}`
              : `<span class="inline-tip" data-term="No game designation" style="color:var(--text-muted);font-size:0.78rem;">No game designation</span>`;
            const nameHtml = entry
              ? `<button type="button" class="player-btn" data-player-key="${{esc(entry.modalKey)}}">${{esc(p.name)}}</button>`
              : `<strong>${{esc(ip.name)}}</strong>`;
            const listTag = !isAct
              ? ` <span class="unit-tag">(${{esc((p && p.roster_list) || "Reserve")}})</span>`
              : "";
            return `
              <tr>
                <td class="num"><span class="jersey-badge ${{badgeCls}}">${{esc(jersey)}}</span></td>
                <td>${{nameHtml}}${{listTag}}</td>
                <td><span class="pos-tag">${{esc(ip.pos)}}</span></td>
                <td>${{esc(ip.injury)}}</td>
                <td>${{pracPill(ip.practice[0])}}</td>
                <td>${{pracPill(ip.practice[1])}}</td>
                <td>${{pracPill(ip.practice[2])}}</td>
                <td>${{gsHtml}}</td>
              </tr>
            `;
          }}).join("")}}
        </tbody>
      </table>
    </div></div>
  `;
  root.innerHTML = `
    ${{provisionalBannerHtml()}}
    <div style="margin-bottom:10px;font-size:0.82rem;color:var(--text-muted);">
      Practice participation from official 49ers.com Injury Report (<span class="inline-tip" data-term="DNP">DNP</span> = Did Not Participate, <span class="inline-tip" data-term="LP">LP</span> = Limited, <span class="inline-tip" data-term="FP">FP</span> = Full). Game status combines 49ers.com &amp; ESPN designations; dashed amber <strong>*</strong> badges mark provisional breaking beat reports not yet on 49ers.com.
    </div>
    ${{injBodyHtml}}
  `;
  bindPlayerButtons(root);
}}

function renderTransactionsPanel() {{
  const q = STATE.txSearch.trim().toLowerCase();
  const txs = (ROSTER_DATA.transactions || []).filter(t => !q || t.summary.toLowerCase().includes(q) || t.date.toLowerCase().includes(q) || t.month.toLowerCase().includes(q));
  const grouped = [];
  const seen = new Map();
  txs.forEach(t => {{
    if (!seen.has(t.month)) {{
      const obj = {{ month: t.month, items: [] }};
      seen.set(t.month, obj);
      grouped.push(obj);
    }}
    seen.get(t.month).items.push(t);
  }});
  const history = ROSTER_DATA.sync_history || [];

  const root = document.getElementById("panel-root");
  root.innerHTML = `
    ${{provisionalBannerHtml()}}
    <div class="controls-bar">
      <div class="controls-row">
        <div>
          <div style="font-weight:700;font-size:0.88rem;">Official 49ers Transactions (${{txs.length}})</div>
          <div style="font-size:0.73rem;color:var(--text-muted);">Showing the ${{(ROSTER_DATA.transactions || []).length}} most recent entries from 49ers.com/team/transactions/ · Inline # badges reflect current 2026 roster numbers.</div>
        </div>
        <div class="search-wrap" role="search">
          <input id="tx-search" class="search-input" type="text" placeholder="Search player or move..." value="${{esc(STATE.txSearch)}}">
        </div>
      </div>
    </div>
    ${{grouped.map(g => `
      <div class="tx-month">
        <h3>${{esc(g.month)}}</h3>
        ${{g.items.map(t => `<div class="tx-item"><span class="tx-date">${{esc(t.date)}}</span><span>${{decoratePlayerNumbersHtml(t.summary)}}</span></div>`).join("")}}
      </div>
    `).join("") || `<div class="table-card"><div class="empty-state">No transactions match that search.</div></div>`}}
    ${{history.length ? `
      <div class="tx-month" style="margin-top:24px;">
        <h3>Automated Roster Sync Log</h3>
        ${{history.slice().reverse().slice(0, 12).map(h => `
          <div class="tx-item">
            <span class="tx-date">Rev ${{esc(h.rev)}}</span>
            <span><strong>${{esc(h.timestamp_pt)}}</strong> — ${{esc(h.note)}}</span>
          </div>
        `).join("")}}
      </div>
    ` : ""}}
  `;
  const inp = document.getElementById("tx-search");
  if (inp) {{
    inp.addEventListener("input", () => {{
      const pos = inp.selectionStart; STATE.txSearch = inp.value; renderTransactionsPanel();
      const inp2 = document.getElementById("tx-search");
      if (inp2) {{ inp2.focus(); inp2.setSelectionRange(pos, pos); }}
    }});
  }}
  bindPlayerButtons(root);
}}

function bindPlayerButtons(root) {{
  root.querySelectorAll("[data-player-key]").forEach(btn => {{
    btn.addEventListener("click", () => {{
      const raw = btn.getAttribute("data-player-key") || "";
      const colonIdx = raw.indexOf(":");
      const listKey = colonIdx >= 0 ? raw.slice(0, colonIdx) : raw;
      const name = colonIdx >= 0 ? raw.slice(colonIdx + 1) : "";
      const opp = ROSTER_DATA.next_opponent || {{ active: [], injured_reserve: [], reserve_other: [], practice_squad: [] }};
      let pool = [];
      if (listKey === "active") pool = ROSTER_DATA.active;
      else if (listKey === "reserve") pool = [...ROSTER_DATA.injured_reserve, ...ROSTER_DATA.reserve_other];
      else if (listKey === "ps") pool = ROSTER_DATA.practice_squad;
      else if (listKey === "opp_active") pool = opp.active || [];
      else if (listKey === "opp_reserve") pool = [...(opp.injured_reserve || []), ...(opp.reserve_other || [])];
      else if (listKey === "opp_ps") pool = opp.practice_squad || [];
      const p = pool.find(x => x.name === name);
      if (p) openPlayerDialog(p);
    }});
  }});
}}

function openPlayerDialog(p) {{
  const dlg = document.getElementById("player-dialog");
  document.getElementById("dlg-title").textContent = `#${{p.jersey || "—"}} ${{p.name}}`;
  const teamTag = p.team_name ? `${{p.team_name}} · ` : "";
  const rlist = p.roster_list || "Active";
  document.getElementById("dlg-sub").textContent = `${{teamTag}}${{p.pos}} · ${{p.unit}} · ${{rlist}}${{p.depth_slot ? " · Depth: " + p.depth_slot : ""}}`;
  const bioLabel = p.team_name ? "Open Official ESPN Bio →" : "Open Official 49ers.com Bio →";
  const posDisp = p.pos_official && p.pos_official !== p.pos
    ? `${{esc(p.pos)}} (Club: ${{esc(p.pos_official)}})`
    : esc(p.pos);
  const gameDesigText = p.game_status
    ? p.game_status
    : (rlist !== "Active" ? `Ineligible (${{rlist}})` : "No game designation");
  document.getElementById("dlg-body").innerHTML = `
    <div style="display:flex;gap:8px;flex-wrap:wrap;align-items:center;">
      ${{statusBadgeHtml(p)}}
      ${{p.nfl_verified ? `<span class="status-pill status-ok">Verified on NFL.com</span>` : ""}}
      ${{p.injury_detail ? `<span class="status-pill status-warn">${{esc(p.injury_detail)}}</span>` : ""}}
    </div>
    ${{p.provisional ? `
      <div class="prov-banner" style="margin:10px 0 0;padding:9px 11px;">
        <div style="font-weight:800;color:var(--warn-fg);font-size:0.8rem;">* Provisional Breaking News (${{esc(p.provisional.badge)}})</div>
        <div style="font-size:0.78rem;margin-top:3px;">${{esc(p.provisional.note)}}</div>
        <div style="font-size:0.76rem;color:var(--text-muted);margin-top:3px;">"${{esc(p.provisional.excerpt)}}"</div>
        ${{p.provisional.url ? `<a class="news-link" href="${{esc(p.provisional.url)}}" target="_blank" rel="noopener noreferrer" style="display:inline-block;margin-top:4px;">View Breaking Report →</a>` : ""}}
      </div>
    ` : ""}}
    <div class="dlg-grid">
      <div class="dlg-stat"><div class="dlg-stat-l">Height / Weight</div><div class="dlg-stat-v">${{esc(p.height)}} / ${{esc(p.weight)}} lb</div></div>
      <div class="dlg-stat"><div class="dlg-stat-l">Age / Exp</div><div class="dlg-stat-v">${{esc(p.age)}} yrs / Exp ${{esc(p.exp)}}</div></div>
      <div class="dlg-stat"><div class="dlg-stat-l">Position</div><div class="dlg-stat-v">${{posDisp}}</div></div>
      <div class="dlg-stat"><div class="dlg-stat-l">Game Status</div><div class="dlg-stat-v">${{esc(gameDesigText)}}</div></div>
      <div class="dlg-stat"><div class="dlg-stat-l">Roster List</div><div class="dlg-stat-v">${{esc(rlist)}}</div></div>
      <div class="dlg-stat"><div class="dlg-stat-l">College</div><div class="dlg-stat-v">${{esc(p.college)}}</div></div>
    </div>
    ${{p.profile_url ? `<a class="ext-link" href="${{esc(p.profile_url)}}" target="_blank" rel="noopener noreferrer">${{bioLabel}}</a>` : ""}}
  `;
  if (typeof dlg.showModal === "function") dlg.showModal();
  annotateGlossaryTerms(dlg);
}}

function renderAll() {{
  renderTabs();
  if (STATE.tab === "active") renderActivePanel();
  else if (STATE.tab === "playoffs") renderPlayoffsPanel();
  else if (STATE.tab === "scenarios") renderScenariosPanel();
  else if (STATE.tab === "challengers") renderChallengersPanel();
  else if (STATE.tab === "betting") renderBettingPanel();
  else if (STATE.tab === "opponent") renderOpponentPanel();
  else if (STATE.tab === "news") renderNewsPanel();
  else if (STATE.tab === "bracket") renderBracketPanel();
  else if (STATE.tab === "reserve") renderReserveOrPsPanel("reserve");
  else if (STATE.tab === "ps") renderReserveOrPsPanel("ps");
  else if (STATE.tab === "depth") renderDepthPanel();
  else if (STATE.tab === "injuries") renderInjuriesPanel();
  else if (STATE.tab === "transactions") renderTransactionsPanel();
  else if (STATE.tab === "glossary") renderGlossaryPanel();
  annotateGlossaryTerms(document.getElementById("panel-root"));
  annotateGlossaryTerms(document.getElementById("kpi-grid"));
}}

document.getElementById("dlg-close").addEventListener("click", () => {{
  const dlg = document.getElementById("player-dialog");
  if (dlg.open) dlg.close();
}});
document.getElementById("player-dialog").addEventListener("click", (e) => {{
  if (e.target === e.currentTarget) e.currentTarget.close();
}});

initTheme();
initLayout();
initGlossaryTooltips();
renderHeader();
renderKPIs();
renderAll();
</script>
</body>
</html>
"""


def main() -> int:
    ap = argparse.ArgumentParser(description="Fetch, cross-check, and render the 49ers Roster & Playoff Center.")
    ap.add_argument("--bump", default="", help="Optional manual revision note to force a revision bump.")
    ap.add_argument("--force-rebuild", action="store_true", help="Always rewrite HTML even if unchanged.")
    ap.add_argument("--json-summary", action="store_true", help="Emit machine-readable JSON summary to stdout.")
    args = ap.parse_args()

    root, source_dir, web_dir = resolve_paths()
    source_dir.mkdir(parents=True, exist_ok=True)
    web_dir.mkdir(parents=True, exist_ok=True)

    now_utc = datetime.now(timezone.utc)
    now_pt = now_utc.astimezone(PT)
    ts_utc = now_utc.strftime("%Y-%m-%dT%H:%M:%SZ")
    ts_pt = now_pt.strftime("%b %d, %Y %I:%M %p %Z")

    # 1. Fetch Primary (49ers.com) — required
    niners_html = fetch_text(URLS["niners_roster"])
    niners = parse_niners_roster(niners_html)
    if not (40 <= len(niners["active"]) <= 60):
        raise RuntimeError(
            f"Sanity guard triggered: 49ers.com returned {len(niners['active'])} active players (expected ~53)."
        )

    # 2. Fetch Secondary Official Cross-Check (NFL.com)
    nfl_data = {"active_keys": {}, "by_norm": {}, "status_counts": {}}
    nfl_ok = False
    try:
        nfl_data = parse_nfl_roster(fetch_text(URLS["nfl_roster"]))
        nfl_ok = len(nfl_data["active_keys"]) > 0
    except Exception as exc:
        print(f"Warning: NFL.com cross-check fetch failed: {exc}", file=sys.stderr)

    # 3. Fetch Transactions & Injury Report from 49ers.com
    transactions: list[dict] = []
    try:
        transactions = parse_transactions(fetch_text(URLS["niners_transactions"]))
    except Exception as exc:
        print(f"Warning: 49ers.com transactions fetch failed: {exc}", file=sys.stderr)

    injury_report = {"days": ["Wed", "Thu", "Fri"], "players": []}
    try:
        injury_report = parse_niners_injuries(fetch_text(URLS["niners_injuries"]))
    except Exception as exc:
        print(f"Warning: 49ers.com injury report fetch failed: {exc}", file=sys.stderr)

    # 4. Fetch ESPN Roster & Depth Chart Enrichment
    espn_roster_json = None
    espn_depth_json = None
    try:
        espn_roster_json = json.loads(fetch_text(URLS["espn_roster"]))
    except Exception as exc:
        print(f"Warning: ESPN roster enrichment failed: {exc}", file=sys.stderr)
    try:
        espn_depth_json = json.loads(fetch_text(URLS["espn_depth"]))
    except Exception as exc:
        print(f"Warning: ESPN depth chart enrichment failed: {exc}", file=sys.stderr)

    espn = parse_espn_data(espn_roster_json, espn_depth_json)
    niners_inj_map = {norm_name(p["name"]): p for p in injury_report["players"]}

    # 5. Build Live Playoff Seeding, #1 Seed Simulation, Betting Odds & Bracket
    playoffs_data: dict = {}
    try:
        playoffs_data = playoff_engine.build_playoffs_and_betting(source_dir)
    except Exception as exc:
        print(f"Warning: Playoff/betting engine failed: {exc}", file=sys.stderr)

    # Cross-check 49ers.com Active vs NFL.com ACT
    s49 = {norm_name(p["name"]): p["name"] for p in niners["active"]}
    snfl = nfl_data["active_keys"]
    only_49 = [s49[k] for k in s49 if k not in snfl] if nfl_ok else []
    only_nfl = [snfl[k] for k in snfl if k not in s49] if nfl_ok else []
    if not nfl_ok:
        ver_status = "SINGLE_SOURCE_FALLBACK"
    elif not only_49 and not only_nfl:
        ver_status = "VERIFIED_MATCH"
    else:
        ver_status = "MINOR_DIFF"

    verification = {
        "status": ver_status,
        "niners_active_count": len(niners["active"]),
        "nfl_active_count": len(snfl),
        "only_on_49ers": only_49,
        "only_on_nfl": only_nfl,
    }

    reconciled_ps_raw = reconcile_practice_squad(niners["practice_squad"], nfl_data, espn["by_norm"]) if nfl_ok else niners["practice_squad"]

    active_players = enrich_players(
        niners["active"], nfl_data["by_norm"], espn["by_norm"], espn["player_roles"], niners_inj_map, now_pt, is_active_list=True
    )
    ir_players = enrich_players(
        niners["injured_reserve"], nfl_data["by_norm"], espn["by_norm"], {}, niners_inj_map, now_pt, is_active_list=False
    )
    reserve_other = enrich_players(
        niners["reserve_other"], nfl_data["by_norm"], espn["by_norm"], {}, niners_inj_map, now_pt, is_active_list=False
    )
    ps_players = enrich_players(
        reconciled_ps_raw, nfl_data["by_norm"], espn["by_norm"], {}, niners_inj_map, now_pt, is_active_list=False
    )

    # 6. Fetch 49ers-Only Beat Writer & National Insider News + Provisional Roster Signals
    news_data: dict = {"items": [], "provisional_alerts": [], "sources_monitored": []}
    prov_map: dict[str, dict] = {}
    if news_engine is not None:
        try:
            news_data, prov_map = news_engine.build_niners_news_and_provisional(
                active_players, ir_players, reserve_other, ps_players
            )
        except Exception as exc:
            print(f"Warning: 49ers news engine failed: {exc}", file=sys.stderr)

    for plist in (active_players, ir_players, reserve_other, ps_players):
        for p in plist:
            p["provisional"] = prov_map.get(p["name"])

    reconciled_depth = reconcile_depth_chart(
        espn["depth_units"], active_players, ir_players, reserve_other, ps_players
    )

    # 7. Fetch Next 49ers Opponent Roster, Depth Chart & Official Club Injury Report (auto-advances week by week!)
    next_opponent_data = None
    try:
        sf_up = ((playoffs_data.get("betting") or {}).get("sf_upcoming")) or []
        next_opponent_data = fetch_next_opponent(sf_up, now_pt)
    except Exception as exc:
        print(f"Warning: Next opponent scouting fetch failed: {exc}", file=sys.stderr)

    roster_path = source_dir / "roster.json"
    state_path = source_dir / "sync_state.json"
    prev_roster = json.loads(roster_path.read_text(encoding="utf-8")) if roster_path.is_file() else None
    prev_state = json.loads(state_path.read_text(encoding="utf-8")) if state_path.is_file() else {}

    payload = {
        "team": espn["team"],
        "verification": verification,
        "active": active_players,
        "injured_reserve": ir_players,
        "reserve_other": reserve_other,
        "practice_squad": ps_players,
        "injury_report": injury_report,
        "depth_chart": reconciled_depth,
        "transactions": transactions,
        "playoffs": playoffs_data,
        "news": news_data,
        "next_opponent": next_opponent_data,
    }

    roster_fp, full_fp = compute_fingerprints(payload)
    prev_roster_fp = prev_state.get("roster_fingerprint", prev_state.get("fingerprint"))
    prev_full_fp = prev_state.get("fingerprint")

    actual_roster_changed = (prev_roster_fp != roster_fp) or (prev_roster is None)
    roster_changed = actual_roster_changed or bool(args.bump)
    content_changed = (prev_full_fp != full_fp) or roster_changed

    # Separate real roster change timestamp from dashboard/UI update timestamp!
    if actual_roster_changed:
        last_roster_changed_utc = ts_utc
        last_roster_changed_pt = ts_pt
    else:
        last_roster_changed_utc = prev_state.get("last_roster_changed_utc") or prev_state.get("last_changed_utc", ts_utc)
        last_roster_changed_pt = prev_state.get("last_roster_changed_pt") or prev_state.get("last_changed_pt", ts_pt)

    history: list[dict] = list(prev_state.get("history", []))
    if roster_changed:
        rev = int(prev_state.get("revision", 0)) + 1
        diff = compute_diff(prev_roster, payload)
        note = args.bump.strip() if args.bump.strip() else diff["summary"]
        last_changed_utc = ts_utc
        last_changed_pt = ts_pt
        history.append({
            "rev": rev, "timestamp_utc": ts_utc, "timestamp_pt": ts_pt,
            "fingerprint": full_fp, "active_count": len(active_players),
            "note": note, "bullets": diff["bullets"],
        })
        history = history[-50:]
    else:
        rev = int(prev_state.get("revision", 1))
        diff = {
            "initial": False,
            "summary": "Standings, #1 seed odds, or betting lines refreshed." if content_changed else "No roster or playoff changes detected.",
            "bullets": [],
        }
        last_changed_utc = prev_state.get("last_changed_utc", ts_utc)
        last_changed_pt = prev_state.get("last_changed_pt", ts_pt)

    meta = {
        "revision": rev,
        "fingerprint": full_fp,
        "roster_fingerprint": roster_fp,
        "last_checked_utc": ts_utc,
        "last_checked_pt": ts_pt,
        "last_changed_utc": last_changed_utc,
        "last_changed_pt": last_changed_pt,
        "last_roster_changed_utc": last_roster_changed_utc,
        "last_roster_changed_pt": last_roster_changed_pt,
    }
    payload["meta"] = meta
    payload["sync_history"] = history

    # Save roster.json (omit heavy base64 logo blobs from roster.json to keep JSON crisp; logos live in team_logos.json)
    payload_for_json = dict(payload)
    if playoffs_data:
        po_slim = dict(playoffs_data)
        po_slim.pop("logos", None)
        payload_for_json["playoffs"] = po_slim
    roster_path.write_text(json.dumps(payload_for_json, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")

    sync_state = {
        "revision": rev,
        "fingerprint": full_fp,
        "roster_fingerprint": roster_fp,
        "drive_synced_rev": prev_state.get("drive_synced_rev", 0),
        "drive_synced_fingerprint": prev_state.get("drive_synced_fingerprint", ""),
        "changelog_synced_rev": prev_state.get("changelog_synced_rev", 0),
        "last_checked_utc": ts_utc,
        "last_checked_pt": ts_pt,
        "last_changed_utc": last_changed_utc,
        "last_changed_pt": last_changed_pt,
        "last_roster_changed_utc": last_roster_changed_utc,
        "last_roster_changed_pt": last_roster_changed_pt,
        "active_count": len(active_players),
        "ir_count": len(ir_players),
        "reserve_other_count": len(reserve_other),
        "practice_squad_count": len(ps_players),
        "verification": verification,
        "latest_diff": diff,
        "history": history,
    }
    state_path.write_text(json.dumps(sync_state, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")

    # Render standalone self-contained HTML editions (Desktop+Auto & dedicated Mobile Phone Edition!)
    html_text = render_html(payload, default_layout="auto")
    mobile_html_text = render_html(payload, default_layout="mobile")
    (root / "49ers.html").write_text(html_text, encoding="utf-8")
    (root / "49ers_mobile.html").write_text(mobile_html_text, encoding="utf-8")
    (web_dir / "index.html").write_text(html_text, encoding="utf-8")
    (web_dir / "49ers.html").write_text(html_text, encoding="utf-8")
    (web_dir / "mobile.html").write_text(mobile_html_text, encoding="utf-8")
    (web_dir / "49ers_mobile.html").write_text(mobile_html_text, encoding="utf-8")
    (web_dir / "roster.json").write_text(json.dumps(payload_for_json, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")

    summary_out = {
        "changed": content_changed,
        "roster_changed": roster_changed,
        "revision": rev,
        "fingerprint": full_fp,
        "active_count": len(active_players),
        "ir_count": len(ir_players),
        "reserve_other_count": len(reserve_other),
        "practice_squad_count": len(ps_players),
        "verification": verification,
        "last_checked_pt": ts_pt,
        "last_changed_pt": last_changed_pt,
        "diff_summary": diff["summary"],
        "diff_bullets": diff["bullets"],
    }
    if args.json_summary:
        print(json.dumps(summary_out, indent=2))
    else:
        status_word = "CHANGED" if content_changed else "UNCHANGED"
        print(
            f"[{status_word}] Rev {rev} | Active: {len(active_players)}/53 ({ver_status}) | "
            f"IR: {len(ir_players)} | PUP/Other: {len(reserve_other)} | PS: {len(ps_players)} | "
            f"Checked: {ts_pt}"
        )
        if content_changed:
            print(f"  Summary: {diff['summary']}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
