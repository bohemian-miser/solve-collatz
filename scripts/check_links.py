#!/usr/bin/env python3
"""Check that every `url` in frontier/PRIOR_WORK.toml resolves (HTTP status < 400).

A DOI that does not resolve, or a moved repository, shows up here before an agent cites it.

Usage:
  python3 scripts/check_links.py [--timeout 10]
  python3 scripts/check_links.py --self-test
"""

from __future__ import annotations

import argparse
import pathlib
import sys
import tomllib
import urllib.error
import urllib.request

REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent


def status(url: str, timeout: float) -> int | str:
    req = urllib.request.Request(url, method="HEAD", headers={"User-Agent": "solve-anything-linkcheck"})
    try:
        with urllib.request.urlopen(req, timeout=timeout) as r:
            return r.status
    except urllib.error.HTTPError as e:
        if e.code in (403, 405):  # some sites refuse HEAD; retry with GET
            try:
                with urllib.request.urlopen(urllib.request.Request(
                        url, headers={"User-Agent": "solve-anything-linkcheck"}), timeout=timeout) as r:
                    return r.status
            except urllib.error.HTTPError as e2:
                return e2.code
            except OSError as e2:
                return type(e2).__name__
        return e.code
    except OSError as e:
        return type(e).__name__


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--timeout", type=float, default=10)
    ap.add_argument("--self-test", action="store_true")
    args = ap.parse_args()
    if args.self_test:
        ok = status("http://127.0.0.1:9/", 1) not in range(200, 400)
        print("PASS: check_links.py reports unreachable URLs." if ok else "FAIL: check_links.py",
              file=sys.stdout if ok else sys.stderr)
        return 0 if ok else 1
    p = REPO_ROOT / "frontier" / "PRIOR_WORK.toml"
    works = tomllib.loads(p.read_text(encoding="utf-8")).get("work", []) if p.exists() else []
    bad = 0
    for w in works:
        st = status(w["url"], args.timeout)
        good = isinstance(st, int) and st < 400
        bad += not good
        print(f"{'OK  ' if good else 'BAD '} {st}  {w['id']}  {w['url']}")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
