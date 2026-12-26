#!/usr/bin/env python3
"""Live 49ers-Only Beat Writer & National Insider News Engine + Provisional Roster Alert Detector.

Fetches 100% public, zero-login sources (works identically on local sync and GitHub Actions):
  - Bluesky Public API: Matt Maiocco, Matt Barrows, NBC Sports 49ers, Jennifer Lee Chan,
    and Ian Rapoport (strictly filtered to 49ers-relevant posts only)
  - Official Beat RSS: David Lombardi (SF Standard), NBC Sports Bay Area 49ers
  - Breaking News APIs: ESPN 49ers Team News, Google News RSS (49ers + Schefter/Rapoport/beat writers)

Reconciles breaking injury/roster-move reports (last 48h) against official 49ers.com / NFL.com
tables. Whenever a trusted beat writer or insider breaks an injury/out/IR/activation/elevation/
waiver update BEFORE official 49ers.com updates, attaches a `provisional` (*) badge to the
affected player and lists it prominently until official sources catch up.
"""
from __future__ import annotations

import email.utils
import gzip
import html as html_lib
import http.client
import json
import re
import sys
import time
import unicodedata
import urllib.parse
import urllib.request
import xml.etree.ElementTree as ET
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timedelta, timezone
from zoneinfo import ZoneInfo

PT = ZoneInfo("America/Los_Angeles")
USER_AGENT = (
    "Mozilla/5.0 (Macintosh; Intel Mac OS X 10_15_7) "
    "AppleWebKit/537.36 (KHTML, like Gecko) Chrome/131.0.0.0 Safari/537.36"
)

BLUESKY_ACCOUNTS = [
    ("mattmaiocco.bsky.social", "Matt Maiocco", "NBC Sports Bay Area", True, True),
    ("mattbarrows.bsky.social", "Matt Barrows", "The Athletic", True, True),
    ("nbcs49ers.bsky.social", "NBC Sports 49ers", "NBC Sports Bay Area", True, True),
    ("jenniferleechan.bsky.social", "Jennifer Lee Chan", "NBC Sports Bay Area", True, True),
    ("rapsheet.bsky.social", "Ian Rapoport", "NFL Network", False, True),
]
# Tuple fields: (handle, display_name, outlet, is_team_beat, is_tier1_breaking)

RSS_FEEDS = [
    ("David Lombardi", "SF Standard", "https://sfstandard.com/author/david-lombardi/feed/", True, True),
    ("NBC Sports Bay Area", "NBC Sports Bay Area", "https://www.nbcsportsbayarea.com/nfl/san-francisco-49ers/feed/", True, True),
    (
        "Beat & National Scoops",
        "Google News",
        "https://news.google.com/rss/search?q=(%22Adam+Schefter%22+OR+%22Ian+Rapoport%22+OR+%22Matt+Maiocco%22+OR+%22David+Lombardi%22+OR+%22Matt+Barrows%22)+%2249ers%22+when:3d&hl=en-US&gl=US&ceid=US:en",
        False,
        False,
    ),
]

ESPN_SF_NEWS_URL = "https://site.api.espn.com/apis/site/v2/sports/football/nfl/news?team=25&limit=15"

SF_KEYWORDS_RE = re.compile(
    r"\b(49ers|niners|san\s+francisco|santa\s+clara|levi'?s\s+stadium|kyle\s+shanahan|shanahan|john\s+lynch|klay\s+kubiak|#49ers|#fttb|#sfvs\w+)\b",
    re.IGNORECASE,
)

OTHER_TEAM_ONLY_RE = re.compile(
    r"\b(packers|cowboys|broncos|seahawks|eagles|chiefs|bears|lions|vikings|rams|bills|ravens|steelers|bengals|texans|jaguars|patriots|jets|dolphins|chargers|raiders|commanders|giants|panthers|buccaneers|falcons|saints|cardinals|browns|colts|titans)\b",
    re.IGNORECASE,
)

TRUSTED_REPORTER_CITE_RE = re.compile(
    r"\b(adam\s+schefter|schefter|ian\s+rapoport|rapoport|matt\s+maiocco|maiocco|matt\s+barrows|barrows|david\s+lombardi|lombardi|nick\s+wagoner|jennifer\s+lee\s+chan)\b",
    re.IGNORECASE,
)

# Strict allowlist for Google News RSS so secondary aggregators/stale trackers (Webzone, BVM, Roundtable) are excluded
GNEWS_ALLOWED_OUTLETS = {
    "espn",
    "nfl.com",
    "49ers.com",
    "san francisco 49ers",
    "nbc sports",
    "nbc sports bay area",
    "nbc sports bay area & california",
    "the athletic",
    "the new york times",
    "san francisco chronicle",
    "the san francisco standard",
    "san francisco standard",
    "the mercury news",
    "mercury news",
    "associated press",
    "ap news",
    "cbs sports",
    "fox sports",
    "profootballtalk",
    "pro football talk",
    "sports illustrated",
}

STALE_EVERGREEN_RE = re.compile(
    r"\b(practice\s+squad\s+tracker|every\s+signing\s+revealed|2026\s+depth\s+chart|roster\s+tracker|free\s+agency\s+tracker)\b",
    re.IGNORECASE,
)


def fetch_text(url: str, timeout: int = 12) -> str:
    req = urllib.request.Request(
        url,
        headers={
            "User-Agent": USER_AGENT,
            "Accept-Encoding": "gzip",
            "Connection": "close",
        },
    )
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        try:
            raw = resp.read()
        except http.client.IncompleteRead as exc:
            raw = exc.partial
        if resp.headers.get("Content-Encoding", "").lower() == "gzip" or raw[:2] == b"\x1f\x8b":
            try:
                raw = gzip.decompress(raw)
            except Exception:
                pass
        return raw.decode("utf-8", "replace")


def clean_html_text(raw: str) -> str:
    s = re.sub(r"<[^>]+>", " ", raw or "")
    s = html_lib.unescape(s)
    return " ".join(s.split())


def norm_key(text: str) -> str:
    s = unicodedata.normalize("NFKD", text).encode("ascii", "ignore").decode("ascii")
    return re.sub(r"[^a-z0-9]+", "", s.lower())


def is_mostly_english(text: str) -> bool:
    if not text:
        return False
    non_ascii = sum(1 for ch in text if ord(ch) > 127 and ch not in "’‘“”—–•·…éñáíóú")
    return non_ascii <= 2


def parse_dt(raw: str, naive_tz=timezone.utc) -> datetime | None:
    if not raw:
        return None
    s = raw.strip()
    # Handle 12-hour AM/PM WordPress/NBC Bay Area format FIRST, because
    # email.utils.parsedate_to_datetime() silently drops trailing "PM" and parses 4:25 PM as 4:25 AM!
    if re.search(r"\b(?:AM|PM)\s*$", s, re.I):
        for fmt in ("%a, %b %d %Y %I:%M:%S %p", "%a, %d %b %Y %I:%M:%S %p"):
            try:
                dt = datetime.strptime(s, fmt)
                return dt.replace(tzinfo=naive_tz).astimezone(timezone.utc)
            except Exception:
                pass
    try:
        dt = datetime.fromisoformat(s.replace("Z", "+00:00"))
        return dt.astimezone(timezone.utc) if dt.tzinfo else dt.replace(tzinfo=naive_tz).astimezone(timezone.utc)
    except Exception:
        pass
    try:
        dt = email.utils.parsedate_to_datetime(s)
        return dt.astimezone(timezone.utc) if dt.tzinfo else dt.replace(tzinfo=naive_tz).astimezone(timezone.utc)
    except Exception:
        pass
    for fmt in ("%a, %b %d %Y %I:%M:%S %p", "%a, %d %b %Y %H:%M:%S"):
        try:
            dt = datetime.strptime(s, fmt)
            return dt.replace(tzinfo=naive_tz).astimezone(timezone.utc)
        except Exception:
            pass
    return None


def fmt_age(dt_utc: datetime, now_utc: datetime) -> str:
    sec = max(0, int((now_utc - dt_utc).total_seconds()))
    if sec < 3600:
        return f"{max(1, sec // 60)}m ago"
    if sec < 86400:
        return f"{sec // 3600}h ago"
    return f"{sec // 86400}d ago"


def build_player_aliases(all_players: list[dict]) -> list[tuple[dict, list[str]]]:
    """Build exact & common beat-writer shorthand aliases for every 49ers player."""
    NICKNAMES = {
        "dominick": ["dom"],
        "christian": ["cmc"],
        "deommodore": ["demo"],
        "c.j.": ["cj"],
        "kyle juszczyk": ["juice"],
    }
    entries = []
    for p in all_players:
        full = p["name"]
        ascii_full = unicodedata.normalize("NFKD", full).encode("ascii", "ignore").decode("ascii")
        no_suffix = re.sub(r"\s+(Jr\.?|Sr\.?|II|III|IV|V)$", "", ascii_full, flags=re.I).strip()
        aliases = {full, ascii_full, no_suffix}
        parts = no_suffix.split()
        if len(parts) >= 2:
            first, rest = parts[0], " ".join(parts[1:])
            if first.lower() in NICKNAMES:
                for nk in NICKNAMES[first.lower()]:
                    aliases.add(f"{nk} {rest}")
            # Remove dots in initials like C.J. -> CJ
            if "." in first:
                aliases.add(f"{first.replace('.', '')} {rest}")
        entries.append((p, sorted(aliases, key=len, reverse=True)))
    return entries


def is_49ers_relevant(title: str, summary: str, is_team_beat: bool, player_full_names: set[str]) -> bool:
    blob = f"{title} {summary}".strip()
    if not is_mostly_english(title or blob[:120]):
        return False
    # Always accept if explicit 49ers keywords appear
    if SF_KEYWORDS_RE.search(blob):
        return True
    # Check if any known 49ers player's full name appears
    low = unicodedata.normalize("NFKD", blob).encode("ascii", "ignore").decode("ascii").lower()
    if any(pn in low for pn in player_full_names):
        return True
    # For 49ers-only feeds (SF Standard Lombardi, NBC Sports 49ers RSS), drop only clearly unrelated other-team-only chatter
    if is_team_beat and not OTHER_TEAM_ONLY_RE.search(blob):
        return True
    return False


def fetch_bluesky_posts(
    account: tuple[str, str, str, bool, bool],
    now_utc: datetime,
    player_full_names: set[str],
) -> list[dict]:
    handle, author, outlet, is_team_beat, is_tier1 = account
    items: list[dict] = []
    try:
        url = f"https://public.api.bsky.app/xrpc/app.bsky.feed.getAuthorFeed?actor={urllib.parse.quote(handle)}&limit=15"
        data = json.loads(fetch_text(url, timeout=10))
    except Exception as exc:
        print(f"Warning: Bluesky fetch failed for {handle}: {exc}", file=sys.stderr)
        return items

    cutoff = now_utc - timedelta(days=7)
    for entry in data.get("feed", []):
        if entry.get("reason"):
            continue  # skip pure reposts to avoid noise/duplication
        post = entry.get("post") or {}
        rec = post.get("record") or {}
        if rec.get("reply"):
            continue  # skip conversational replies
        text = (rec.get("text") or "").strip()
        if not text:
            continue
        dt = parse_dt(rec.get("createdAt", ""))
        if not dt or dt < cutoff:
            continue
        if not is_49ers_relevant(text, "", is_team_beat=False if handle == "rapsheet.bsky.social" else False, player_full_names=player_full_names):
            # Strict check even for beat writers so Packers/Bears watch-party tweets get filtered out!
            continue

        uri = post.get("uri", "")
        rkey = uri.rsplit("/", 1)[-1] if "/" in uri else ""
        web_url = f"https://bsky.app/profile/{handle}/post/{rkey}" if rkey else f"https://bsky.app/profile/{handle}"

        # Extract headline = first line/sentence, body = full cleaned text
        first_line = text.splitlines()[0].strip()
        headline = first_line if len(first_line) <= 135 else first_line[:132].rstrip() + "…"
        items.append({
            "kind": "social",
            "category": "Beat Social" if is_team_beat else "National Insider",
            "source": author,
            "handle": f"@{handle}",
            "outlet": outlet,
            "tier1": is_tier1,
            "title": headline,
            "summary": text,
            "url": web_url,
            "published_utc": dt.strftime("%Y-%m-%dT%H:%M:%SZ"),
            "published_pt": dt.astimezone(PT).strftime("%b %d · %I:%M %p %Z").replace(" 0", " "),
            "age": fmt_age(dt, now_utc),
            "_ts": dt.timestamp(),
        })
    return items


def fetch_rss_feed(
    spec: tuple[str, str, str, bool, bool],
    now_utc: datetime,
    player_full_names: set[str],
) -> list[dict]:
    author_label, outlet, url, is_team_beat, is_tier1 = spec
    items: list[dict] = []
    try:
        xml_text = fetch_text(url, timeout=12)
        root = ET.fromstring(xml_text)
    except Exception as exc:
        print(f"Warning: RSS fetch failed for {author_label}: {exc}", file=sys.stderr)
        return items

    cutoff = now_utc - timedelta(days=10)
    dc_ns = {"dc": "http://purl.org/dc/elements/1.1/"}
    # NBC Sports Bay Area WordPress RSS emits naive Pacific Time timestamps without a TZ offset!
    naive_tz = PT if "nbcsportsbayarea.com" in url else timezone.utc

    for it in root.findall(".//item")[:20]:
        title = clean_html_text(it.findtext("title", ""))
        link = (it.findtext("link") or "").strip()
        desc = clean_html_text(it.findtext("description", ""))
        pub_raw = it.findtext("pubDate", "")
        dt = parse_dt(pub_raw, naive_tz=naive_tz)
        if not title or not dt or dt < cutoff:
            continue

        # Reject re-indexed evergreen tracker pages (e.g. Aug 31 Practice Squad Tracker resurfacing with crawl date)
        if STALE_EVERGREEN_RE.search(title):
            continue

        # Google News titles end with " - Source Name"
        src_outlet = outlet
        if outlet == "Google News" and " - " in title:
            parts = title.rsplit(" - ", 1)
            title = parts[0].strip()
            src_outlet = parts[1].strip()
            if not is_mostly_english(src_outlet):
                continue
            if src_outlet.lower() not in GNEWS_ALLOWED_OUTLETS:
                continue

        # Read actual multi-author <dc:creator> credits when present (e.g. SF Standard multi-byline pieces!)
        creators = [clean_html_text(c.text or "") for c in it.findall("dc:creator", dc_ns) if (c.text or "").strip()]
        item_author = ", ".join(dict.fromkeys(creators)) if (is_team_beat and creators) else (author_label if is_team_beat else src_outlet)

        # Require explicit 49ers relevance
        if not is_49ers_relevant(title, desc[:300], is_team_beat=is_team_beat, player_full_names=player_full_names):
            continue

        # Avoid raw boilerplate in Google News descriptions
        if outlet == "Google News":
            desc = ""
        elif len(desc) > 240:
            desc = desc[:237].rstrip() + "…"

        tier1_flag = is_tier1 or bool(TRUSTED_REPORTER_CITE_RE.search(f"{title} {src_outlet}"))
        items.append({
            "kind": "article",
            "category": "Beat Article" if is_team_beat else "Breaking Scoop",
            "source": item_author,
            "handle": "",
            "outlet": src_outlet,
            "tier1": tier1_flag,
            "title": title,
            "summary": desc,
            "url": link,
            "published_utc": dt.strftime("%Y-%m-%dT%H:%M:%SZ"),
            "published_pt": dt.astimezone(PT).strftime("%b %d · %I:%M %p %Z").replace(" 0", " "),
            "age": fmt_age(dt, now_utc),
            "_ts": dt.timestamp(),
        })
    return items


def fetch_espn_sf_news(now_utc: datetime, player_full_names: set[str]) -> list[dict]:
    items: list[dict] = []
    try:
        data = json.loads(fetch_text(ESPN_SF_NEWS_URL, timeout=10))
    except Exception as exc:
        print(f"Warning: ESPN 49ers news fetch failed: {exc}", file=sys.stderr)
        return items

    cutoff = now_utc - timedelta(days=7)
    for art in data.get("articles", []):
        title = re.sub(r"\s*\(edited\)\s*$", "", (art.get("headline") or "").strip(), flags=re.I)
        desc = re.sub(r"\s*\(edited\)\s*$", "", (art.get("description") or "").strip(), flags=re.I)
        dt = parse_dt(art.get("published", ""))
        if not title or not dt or dt < cutoff:
            continue
        # Strictly require 49ers/player mention in headline or description (drops generic uniform/arrival roundups!)
        if not is_49ers_relevant(title, desc, is_team_beat=False, player_full_names=player_full_names):
            continue
        byline = (art.get("byline") or "ESPN").strip()
        web_url = ((art.get("links") or {}).get("web") or {}).get("href", "")
        items.append({
            "kind": "article",
            "category": "ESPN 49ers",
            "source": byline if byline else "ESPN",
            "handle": "",
            "outlet": "ESPN",
            "tier1": True,
            "title": title,
            "summary": desc[:240],
            "url": web_url,
            "published_utc": dt.strftime("%Y-%m-%dT%H:%M:%SZ"),
            "published_pt": dt.astimezone(PT).strftime("%b %d · %I:%M %p %Z").replace(" 0", " "),
            "age": fmt_age(dt, now_utc),
            "_ts": dt.timestamp(),
        })
    return items


def detect_provisional_signals(
    news_items: list[dict],
    active_players: list[dict],
    ir_players: list[dict],
    reserve_other: list[dict],
    ps_players: list[dict],
    now_utc: datetime,
) -> dict[str, dict]:
    """Scan recent (<=48h) Tier-1 beat/insider items for breaking injury or roster-move signals
    not yet reflected on official 49ers.com / NFL.com tables.

    Returns dict mapping canonical player name -> provisional alert dict.
    """
    all_players = active_players + ir_players + reserve_other + ps_players
    player_aliases = build_player_aliases(all_players)
    cutoff_ts = (now_utc - timedelta(hours=48)).timestamp()

    # Priority: higher number wins if multiple provisional alerts for same player
    PRIORITY = {
        "WAIVED*": 6,
        "IR*": 5,
        "ACTIVATED*": 5,
        "ELEVATED*": 4,
        "OUT*": 4,
        "DOUBTFUL*": 3,
        "QUESTIONABLE*": 2,
    }

    provisional: dict[str, dict] = {}

    def record_signal(player: dict, badge: str, action: str, item: dict, clause: str) -> None:
        pname = player["name"]
        rlist = player.get("roster_list", "")
        off_gs = (player.get("game_status") or "").lower()

        # Reconcile against official 49ers.com state — SKIP if official source ALREADY reflects this!
        if badge == "OUT*" and (off_gs == "out" or rlist != "Active"):
            return
        if badge == "DOUBTFUL*" and (off_gs in ("out", "doubtful") or rlist != "Active"):
            return
        if badge == "QUESTIONABLE*" and (off_gs in ("out", "doubtful", "questionable") or rlist != "Active"):
            return
        if badge == "IR*" and rlist == "Reserve/Injured":
            return
        if badge == "ACTIVATED*" and rlist == "Active":
            return
        if badge == "ELEVATED*" and rlist == "Active":
            return

        prev = provisional.get(pname)
        if prev and PRIORITY.get(prev["badge"], 0) > PRIORITY.get(badge, 0):
            return

        src_label = f"{item['source']} ({item['outlet']})" if item["source"] != item["outlet"] else item["outlet"]
        provisional[pname] = {
            "player": pname,
            "pos": player.get("pos", ""),
            "jersey": player.get("jersey", ""),
            "roster_list": rlist,
            "badge": badge,
            "action": action,
            "source": src_label,
            "published_pt": item["published_pt"],
            "published_utc": item["published_utc"],
            "excerpt": clause[:180],
            "url": item["url"],
            "note": f"Provisional ({badge}) per {src_label} — not yet reflected on official 49ers.com / NFL.com.",
        }

    # Explicit breaking-status clause patterns
    CLAUSE_RULES = [
        # (badge, action, regex matching a clause/sentence)
        ("IR*", "Placed on IR", re.compile(r"\b(placed\s+on\s+(?:the\s+)?(?:injured\s+reserve|ir)|headed\s+to\s+ir|to\s+injured\s+reserve|season[- ]ending|torn\s+(?:acl|achilles))\b", re.I)),
        ("WAIVED*", "Waived / Released", re.compile(r"\b(waived|released|cut\s+by\s+the\s+49ers)\b", re.I)),
        ("ACTIVATED*", "Activated / Promoted", re.compile(r"\b(activated\s+from\s+(?:the\s+)?(?:injured\s+reserve|ir|pup)|promoted\s+to\s+(?:the\s+)?active\s+roster|signed\s+to\s+(?:the\s+)?active\s+roster)\b", re.I)),
        ("ELEVATED*", "PS Elevation", re.compile(r"\b(elevated\s+from\s+(?:the\s+)?practice\s+squad|standard\s+elevation)\b", re.I)),
        ("OUT*", "Ruled Out", re.compile(r"\b(ruled\s+out|rule\s+out|is\s+out\s+(?:for|vs|against|sunday|monday|thursday|week)|will\s+not\s+play|won'?t\s+play|out\s+for\s+week|out\s+vs\.?|declared\s+out|inactive\s+(?:for|vs|today))\b", re.I)),
        ("DOUBTFUL*", "Listed Doubtful", re.compile(r"\b(listed\s+as\s+doubtful|is\s+doubtful|doubtful\s+(?:for|vs|to\s+play))\b", re.I)),
        ("QUESTIONABLE*", "Listed Questionable", re.compile(r"\b(listed\s+as\s+questionable|is\s+questionable|questionable\s+(?:for|vs|to\s+play))\b", re.I)),
    ]

    # Stop-phrases where listed players are replacements / active, NOT the injured players
    NEGATION_RE = re.compile(r"\b(not\s+(?:out|placed|opening|ruled)|replacement|likely\s+replacement|back\s+at\s+practice|cleared\s+to\s+play|expected\s+to\s+play|will\s+play|active\s+today)\b", re.I)

    for item in news_items:
        if not item.get("tier1") or item.get("_ts", 0) < cutoff_ts:
            continue
        full_text = f"{item['title']}\n{item.get('summary', '')}"
        ascii_text = unicodedata.normalize("NFKD", full_text).encode("ascii", "ignore").decode("ascii")

        # 1. Handle multi-line official-style beat reports (e.g., Maiocco's "OUT\nCB ...\nQUESTIONABLE\nLB ...")
        lines = [ln.strip() for ln in ascii_text.splitlines() if ln.strip()]
        section_mode: tuple[str, str] | None = None
        for ln in lines:
            up = ln.upper().rstrip(":")
            if up in ("OUT", "RULED OUT", "INACTIVES", "INACTIVE"):
                section_mode = ("OUT*", "Ruled Out")
                continue
            if up == "DOUBTFUL":
                section_mode = ("DOUBTFUL*", "Listed Doubtful")
                continue
            if up == "QUESTIONABLE":
                section_mode = ("QUESTIONABLE*", "Listed Questionable")
                continue
            if any(k in up for k in ("BACK AT PRACTICE", "LIMITED", "FULL", "LIKELY REPLACEMENT", "ACTIVE", "CLEARED")):
                section_mode = None
                continue
            if section_mode:
                for p, aliases in player_aliases:
                    if any(re.search(r"\b" + re.escape(al) + r"\b", ln, re.I) for al in aliases):
                        record_signal(p, section_mode[0], section_mode[1], item, ln)

        # 2. Clause-level breaking news detection across sentences
        sentences = re.split(r"(?<=[.!?;])\s+|\n+", ascii_text)
        for sent in sentences:
            if not sent or NEGATION_RE.search(sent):
                continue
            for badge, action, pat in CLAUSE_RULES:
                if not pat.search(sent):
                    continue
                for p, aliases in player_aliases:
                    if any(re.search(r"\b" + re.escape(al) + r"\b", sent, re.I) for al in aliases):
                        record_signal(p, badge, action, item, sent)

    return provisional


def build_niners_news_and_provisional(
    active_players: list[dict],
    ir_players: list[dict],
    reserve_other: list[dict],
    ps_players: list[dict],
) -> tuple[dict, dict[str, dict]]:
    """Fetch all 49ers-only news feeds concurrently and compute provisional roster signals."""
    now_utc = datetime.now(timezone.utc)
    all_players = active_players + ir_players + reserve_other + ps_players

    # Full-name set (lowercase ASCII, suffix-stripped) for strict 49ers relevance matching
    player_full_names: set[str] = set()
    for p in all_players:
        af = unicodedata.normalize("NFKD", p["name"]).encode("ascii", "ignore").decode("ascii").lower()
        ns = re.sub(r"\s+(jr\.?|sr\.?|ii|iii|iv|v)$", "", af).strip()
        if len(ns) >= 6:
            player_full_names.add(ns)

    raw_items: list[dict] = []
    with ThreadPoolExecutor(max_workers=8) as ex:
        futs = []
        for acc in BLUESKY_ACCOUNTS:
            futs.append(ex.submit(fetch_bluesky_posts, acc, now_utc, player_full_names))
        for spec in RSS_FEEDS:
            futs.append(ex.submit(fetch_rss_feed, spec, now_utc, player_full_names))
        futs.append(ex.submit(fetch_espn_sf_news, now_utc, player_full_names))
        for fut in futs:
            try:
                raw_items.extend(fut.result())
            except Exception as exc:
                print(f"Warning: news worker failed: {exc}", file=sys.stderr)

    # Deduplicate by normalized headline prefix, preferring direct Beat RSS / ESPN / Social over Google News copies
    # (Google News often mis-parses naive WordPress timestamps as UTC and hides multi-author bylines)
    cat_rank = {"Beat Article": 0, "ESPN 49ers": 1, "Beat Social": 2, "National Insider": 3, "Breaking Scoop": 4}
    by_key: dict[str, dict] = {}
    for it in raw_items:
        k = norm_key(it["title"])[:48]
        if not k:
            continue
        prev = by_key.get(k)
        if prev is None:
            by_key[k] = it
        else:
            r_new = cat_rank.get(it.get("category", ""), 9)
            r_old = cat_rank.get(prev.get("category", ""), 9)
            if r_new < r_old or (r_new == r_old and it.get("_ts", 0) > prev.get("_ts", 0)):
                by_key[k] = it
    deduped = sorted(by_key.values(), key=lambda x: x.get("_ts", 0), reverse=True)[:40]

    # Detect provisional breaking-news roster/injury updates
    provisional_map = detect_provisional_signals(
        deduped, active_players, ir_players, reserve_other, ps_players, now_utc
    )

    # Tag each news item with any players/provisional alerts it relates to
    clean_items = []
    for it in deduped:
        c = {k: v for k, v in it.items() if not k.startswith("_")}
        c["triggers_provisional"] = any(pv["url"] == it["url"] for pv in provisional_map.values())
        clean_items.append(c)

    news_payload = {
        "updated_pt": now_utc.astimezone(PT).strftime("%b %d, %Y %I:%M %p %Z"),
        "sources_monitored": [
            "Matt Maiocco (@mattmaiocco.bsky.social)",
            "Matt Barrows (@mattbarrows.bsky.social)",
            "Ian Rapoport (@rapsheet.bsky.social)",
            "David Lombardi (SF Standard)",
            "NBC Sports Bay Area 49ers",
            "ESPN 49ers & National Scoops (incl. Schefter)",
        ],
        "provisional_alerts": list(provisional_map.values()),
        "items": clean_items,
    }
    return news_payload, provisional_map


if __name__ == "__main__":
    import pathlib
    rpath = pathlib.Path(__file__).resolve().parent / "roster.json"
    r = json.loads(rpath.read_text(encoding="utf-8"))
    news, prov = build_niners_news_and_provisional(
        r["active"], r["injured_reserve"], r["reserve_other"], r["practice_squad"]
    )
    print(f"Total 49ers-only news items: {len(news['items'])} | Provisional alerts (not yet official): {len(prov)}")
    for it in news["items"][:12]:
        print(f"  [{it['kind']:7s}] {it['age']:6s} | {it['source']:20s} ({it['outlet']}) | {it['title'][:90]}")
    # Unit test: simulate official 49ers.com NOT yet having Mike Evans or Deebo Samuel marked OUT
    fake_active = [dict(p, game_status="") if p["name"] in ("Mike Evans", "Deebo Samuel Sr.") else p for p in r["active"]]
    _, test_prov = build_niners_news_and_provisional(fake_active, r["injured_reserve"], r["reserve_other"], r["practice_squad"])
    print("\n[UNIT TEST — Simulated before 49ers.com official update]:")
    for k, v in test_prov.items():
        print(f"  {k}: {v['badge']} ({v['action']}) via {v['source']} | {v['excerpt'][:80]}")
