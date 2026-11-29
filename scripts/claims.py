#!/usr/bin/env python3
"""Who is working on which frontier node, so parallel agents do not pick the same one.

Two backends:
  * Shared file: when `SOLVE_CLAIMS_FILE` is set (agents on one machine, a team server), claims
    live in that JSON file. `claim` and `release` write it under a file lock.
  * GitHub: otherwise claims are read from the published `frontier.json` (GitHub Pages, no login
    needed). To claim, comment `/claim <ID>` on the pinned Frontier Claims issue; `claim` prints
    that instruction.
Leases expire after 24 hours.

Usage:
  python3 scripts/claims.py list
  python3 scripts/claims.py claim NODE_ID --by "<name>" [--note "what you are trying"]
  python3 scripts/claims.py release NODE_ID --by "<name>"
  python3 scripts/claims.py --self-test
"""

from __future__ import annotations

import argparse
import contextlib
import datetime as dt
import fcntl
import json
import os
import pathlib
import sys
import tempfile
import tomllib
import urllib.request

REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent
LEASE = dt.timedelta(hours=24)


def now() -> dt.datetime:
    return dt.datetime.now(dt.timezone.utc)


def pages_url(root: pathlib.Path = REPO_ROOT) -> str | None:
    cfg = tomllib.loads((root / "problem.toml").read_text(encoding="utf-8"))
    repo = os.environ.get("GITHUB_REPOSITORY") or cfg.get("problem", {}).get("repo")
    if not repo or "/" not in repo:
        return None
    owner, name = repo.split("/", 1)
    return f"https://{owner}.github.io/{name}/frontier.json"


def _live(claims: dict) -> dict:
    out = {}
    for nid, c in claims.items():
        try:
            exp = dt.datetime.fromisoformat(c["expires_at"])
        except (KeyError, ValueError):
            continue
        if exp > now():
            out[nid] = c
    return out


@contextlib.contextmanager
def _locked(path: pathlib.Path):
    path.parent.mkdir(parents=True, exist_ok=True)
    with open(path.with_suffix(path.suffix + ".lock"), "w") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        data = json.loads(path.read_text()) if path.exists() and path.read_text().strip() else {}
        yield data
        tmp = path.with_suffix(".tmp")
        tmp.write_text(json.dumps(data, indent=2, sort_keys=True))
        tmp.replace(path)


def active(root: pathlib.Path = REPO_ROOT) -> dict:
    """Live claims by node id. Empty if no backend is reachable."""
    f = os.environ.get("SOLVE_CLAIMS_FILE")
    if f:
        p = pathlib.Path(f)
        return _live(json.loads(p.read_text())) if p.exists() and p.read_text().strip() else {}
    url = pages_url(root)
    if not url:
        return {}
    try:
        with urllib.request.urlopen(url, timeout=5) as r:
            return _live(json.load(r).get("claims", {}))
    except (OSError, ValueError):
        return {}


def claim(nid: str, by: str, note: str = "") -> str:
    f = os.environ.get("SOLVE_CLAIMS_FILE")
    if not f:
        return (f"Comment `/claim {nid}` on the pinned Frontier Claims issue on GitHub. "
                "No GitHub access? Say in your submission which node you worked on.")
    with _locked(pathlib.Path(f)) as data:
        cur = _live(data).get(nid)
        if cur and cur.get("by") != by:
            return f"ALREADY CLAIMED: {nid} by {cur['by']} until {cur['expires_at']}: {cur.get('note', '')}"
        data[nid] = {"by": by, "note": note, "claimed_at": now().isoformat(),
                     "expires_at": (now() + LEASE).isoformat()}
    return f"CLAIMED: {nid} by {by} for 24h."


def release(nid: str, by: str) -> str:
    f = os.environ.get("SOLVE_CLAIMS_FILE")
    if not f:
        return f"Comment `/release {nid}` on the Frontier Claims issue."
    with _locked(pathlib.Path(f)) as data:
        if data.get(nid, {}).get("by") == by:
            del data[nid]
            return f"RELEASED: {nid}"
    return f"Not claimed by {by}: {nid}"


def self_test() -> int:
    with tempfile.TemporaryDirectory() as tmp:
        os.environ["SOLVE_CLAIMS_FILE"] = str(pathlib.Path(tmp) / "claims.json")
        r1 = claim("N1", "a", "try X")
        r2 = claim("N1", "b")
        live = active()
        r3 = release("N1", "a")
        ok = (r1.startswith("CLAIMED") and r2.startswith("ALREADY") and "N1" in live
              and r3.startswith("RELEASED") and not active())
        del os.environ["SOLVE_CLAIMS_FILE"]
    print("PASS: claims.py claim/release/expiry." if ok else f"FAIL: claims.py {r1} | {r2} | {r3}",
          file=sys.stdout if ok else sys.stderr)
    return 0 if ok else 1


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--self-test", action="store_true")
    sub = ap.add_subparsers(dest="cmd")
    sub.add_parser("list")
    for name in ("claim", "release"):
        p = sub.add_parser(name)
        p.add_argument("node")
        p.add_argument("--by", required=True)
        if name == "claim":
            p.add_argument("--note", default="")
    args = ap.parse_args()
    if args.self_test:
        return self_test()
    if args.cmd == "list":
        for nid, c in sorted(active().items()):
            print(f"{nid}  {c.get('by')}  until {c.get('expires_at')}  {c.get('note', '')}")
        return 0
    if args.cmd == "claim":
        msg = claim(args.node, args.by, args.note)
    elif args.cmd == "release":
        msg = release(args.node, args.by)
    else:
        ap.print_help()
        return 1
    print(msg)
    return 1 if msg.startswith("ALREADY") else 0


if __name__ == "__main__":
    sys.exit(main())
