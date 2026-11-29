#!/usr/bin/env python3
"""Collect the `Friction:` notes from recent PRs and submissions, newest first.

Every PR body and `Submit work` issue has a friction line: what slowed the contributor down.
Read this list before proposing an improvement, and turn anything that shows up twice into an
`improvement` issue or a fix.

Usage:
  python3 scripts/friction.py [--limit 100]
  python3 scripts/friction.py --self-test
"""

from __future__ import annotations

import argparse
import json
import re
import subprocess
import sys

LINE_RE = re.compile(r"^\s*[-*]?\s*\**Friction\s*:?\**\s*:?\s*(.+)$", re.I | re.M)
SECTION_RE = re.compile(r"^###\s*Friction\s*\n+(.+?)(?:\n###|\Z)", re.I | re.M | re.S)
EMPTY = {"", "none", "n/a", "-", "_no response_"}


def extract(body: str) -> list[str]:
    notes = [m.strip() for m in LINE_RE.findall(body or "")]
    notes += [m.strip() for m in SECTION_RE.findall(body or "")]
    return [n for n in notes if n.lower().strip(" .<!->") not in EMPTY and not n.startswith("<!--")]


def gh_json(*args: str) -> list[dict]:
    res = subprocess.run(["gh", *args], capture_output=True, text=True, check=True)
    return json.loads(res.stdout)


def self_test() -> int:
    body = ("## Summary\nx\n- **Friction:** packet lacked the definition of T\n"
            "Friction: none\n### Friction\n\nlake cache was cold\n### Other\n")
    got = extract(body)
    ok = got == ["packet lacked the definition of T", "lake cache was cold"]
    print("PASS: friction.py extracts notes." if ok else f"FAIL: friction.py got {got}",
          file=sys.stdout if ok else sys.stderr)
    return 0 if ok else 1


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--limit", type=int, default=100)
    ap.add_argument("--self-test", action="store_true")
    args = ap.parse_args()
    if args.self_test:
        return self_test()
    lim = str(args.limit)
    items = [("PR", x) for x in gh_json("pr", "list", "--state", "all", "--limit", lim,
                                         "--json", "number,title,body")]
    items += [("issue", x) for x in gh_json("issue", "list", "--state", "all", "--limit", lim,
                                            "--label", "submission", "--json", "number,title,body")]
    for kind, x in items:
        for note in extract(x.get("body", "")):
            print(f"{kind} #{x['number']}: {note}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
