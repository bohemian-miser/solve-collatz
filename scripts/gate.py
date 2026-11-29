#!/usr/bin/env python3
"""Decide whether a pull request may merge without a human reading it.

CI (`verify`) already proves the Lean builds with standard axioms. This gate checks what the build
cannot: that the PR does not move the goalposts, and that it adds something. It reads the two
commits with git only and runs none of the PR's code. The `gate` workflow runs the copy of this
script on `main`, so a PR cannot change the rules it is judged by.

PASS needs all of:
  * every changed path is under the Lean root, `frontier/`, `docs/` or `search/` (not
    `search/ci_checks.sh`, which CI executes), and no file is deleted;
  * no Lean declaration is removed or renamed, no theorem or lemma statement changes, and no
    def, structure or other non-proof declaration changes its body;
  * no `axiom` is added, and every new Lean file is imported by the root file (`<lean_root>.lean`),
    so CI builds it;
  * no frontier node or board is removed, no node or board `statement` changes, and no PROVED or
    REFUTED node changes status;
  * a node newly marked PROVED names a `lean_decl` that exists (or, without one, a `lean_file`
    that exists), and so does a board whose best changes with `best_evidence = "lean"`;
  * the PR adds a Lean declaration or changes a file under `frontier/`;
  * at most `max_files` files and `max_added_lines` added lines (`[gate]` in problem.toml).

Anything else is HOLD: an owner reviews it and merges by hand. HOLD is not a rejection.

Usage:
  python3 scripts/gate.py BASE_SHA HEAD_SHA
  python3 scripts/gate.py --self-test
"""

from __future__ import annotations

import argparse
import os
import pathlib
import re
import subprocess
import sys
import tempfile
import tomllib

REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent
DECL = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|public|partial|unsafe)"
                  r"\s+)*(theorem|lemma|def|abbrev|structure|inductive|class|instance|opaque|axiom)"
                  r"\s+([^\s:({\[]+)", re.M)
STOP = re.compile(r"^(?:namespace|end|section|open|variable|set_option|universe|#)\b", re.M)
NS = re.compile(r"^(namespace|end)\s+([A-Za-z0-9_.]+)\s*$", re.M)
PROOF_KINDS = {"theorem", "lemma"}
FROZEN_STATUS = {"PROVED", "REFUTED"}


def git(root: pathlib.Path, *args: str) -> str:
    return subprocess.run(["git", *args], cwd=root, capture_output=True, text=True,
                          check=True).stdout


def show(root: pathlib.Path, rev: str, path: str) -> str | None:
    res = subprocess.run(["git", "show", f"{rev}:{path}"], cwd=root, capture_output=True,
                         text=True)
    return res.stdout if res.returncode == 0 else None


def strip_comments(text: str) -> str:
    text = re.sub(r"/-.*?-/", lambda m: "\n" * m.group().count("\n"), text, flags=re.S)
    return re.sub(r"--[^\n]*", "", text)


def decls(text: str) -> dict[str, tuple[str, str]]:
    """Declarations of a file: full name -> (kind, text to compare).

    For a theorem or lemma the text is the statement (everything before the first `:=`), so a
    new proof of the same statement is fine; for anything else it is the whole declaration."""
    text = strip_comments(text)
    stops = [m.start() for m in STOP.finditer(text)]
    found = list(DECL.finditer(text))
    starts = [m.start() for m in found]
    out, stack = {}, []
    events = sorted([(m.start(), "ns", m) for m in NS.finditer(text)] +
                    [(m.start(), "decl", m) for m in found], key=lambda e: e[0])
    for pos, kind, m in events:
        if kind == "ns":
            if m.group(1) == "namespace":
                stack.extend(m.group(2).split("."))
            else:
                for _ in m.group(2).split("."):
                    if stack:
                        stack.pop()
            continue
        end = min([s for s in starts + stops if s > pos] + [len(text)])
        body = text[m.start(1):end]  # attributes and `private`/`public` may change
        if m.group(1) in PROOF_KINDS:
            body = body.split(":=", 1)[0]
        out[".".join(stack + [m.group(2)])] = (m.group(1), " ".join(body.split()))
    return out


def node_map(text: str | None, key: str) -> dict[str, dict]:
    if not text:
        return {}
    return {n["id"]: n for n in tomllib.loads(text).get(key, []) if "id" in n}


def config(root: pathlib.Path, rev: str) -> dict:
    cfg = tomllib.loads(show(root, rev, "problem.toml") or "")
    gate = cfg.get("gate", {})
    lean_root = cfg.get("problem", {}).get("lean_root", "Problem")
    return {"lean_root": lean_root,
            "allowed": gate.get("auto_paths", [f"{lean_root}/", f"{lean_root}.lean", "frontier/",
                                               "docs/", "search/"]),
            "held": gate.get("held_paths", ["search/ci_checks.sh"]),
            "max_files": gate.get("max_files", 40),
            "max_added_lines": gate.get("max_added_lines", 4000)}


def evaluate(root: pathlib.Path, base: str, head: str) -> tuple[list[str], list[str]]:
    """(reasons to hold, things the PR adds). PASS when the first is empty and the second is not."""
    base = git(root, "merge-base", base, head).strip()
    cfg = config(root, base)
    lean_root = cfg["lean_root"]
    hold, adds = [], []
    rows = [line.split("\t") for line in
            git(root, "diff", "--name-status", "--no-renames", base, head).splitlines() if line]
    paths = [r[-1] for r in rows]
    for status, *rest in rows:
        p = rest[-1]
        if status.startswith("D"):
            hold.append(f"deletes {p}")
        if any(p == h or p.startswith(h) for h in cfg["held"]) or not any(
                p == a or p.startswith(a) for a in cfg["allowed"]):
            hold.append(f"changes {p}, which needs review")
    added = sum(int(a) for a, *_ in (l.split("\t") for l in
                git(root, "diff", "--numstat", base, head).splitlines()) if a.isdigit())
    if len(paths) > cfg["max_files"] or added > cfg["max_added_lines"]:
        hold.append(f"too large for unreviewed merge ({len(paths)} files, {added} added lines)")

    lean = [p for p in paths if p.endswith(".lean") and (p.startswith(f"{lean_root}/")
                                                          or p == f"{lean_root}.lean")]
    before, after = {}, {}
    for p in lean:
        before.update(decls(show(root, base, p) or ""))
        after.update(decls(show(root, head, p) or ""))
    for name, (kind, sig) in before.items():
        if name not in after:
            hold.append(f"removes or renames {kind} {name}")
        elif after[name][1] != sig:
            what = "statement" if kind in PROOF_KINDS else "definition"
            hold.append(f"changes the {what} of {name}")
    for name, (kind, _) in after.items():
        if name not in before:
            if kind == "axiom":
                hold.append(f"adds axiom {name}")
            else:
                adds.append(f"{kind} {name}")
    lakefile = show(root, head, "lakefile.toml") or ""
    barrel = show(root, head, f"{lean_root}.lean") or ""
    for status, *rest in rows:
        p = rest[-1]
        if status.startswith("A") and p.startswith(f"{lean_root}/") and p.endswith(".lean") \
                and "globs" not in lakefile:
            mod = p[:-5].replace("/", ".")
            if not re.search(rf"^(?:public\s+)?import\s+{re.escape(mod)}\s*$", barrel, re.M):
                hold.append(f"new file {p} is not imported by {lean_root}.lean, so CI skips it")

    all_after = None

    def decl_exists(name: str) -> bool:
        nonlocal all_after
        if name in after or any(n.endswith("." + name) for n in after):
            return True
        if all_after is None:
            all_after = {}
            for p in git(root, "ls-tree", "-r", "--name-only", head).splitlines():
                if p.startswith(f"{lean_root}/") and p.endswith(".lean"):
                    all_after.update(decls(show(root, head, p) or ""))
        return name in all_after or any(n.endswith("." + name) for n in all_after)

    for path, key in (("frontier/FRONTIER.toml", "node"), ("frontier/SCOREBOARDS.toml", "board")):
        if path not in paths:
            continue
        old, new = node_map(show(root, base, path), key), node_map(show(root, head, path), key)
        for nid, n in old.items():
            m = new.get(nid)
            if m is None:
                hold.append(f"removes {key} {nid}")
                continue
            if " ".join(str(n.get("statement", "")).split()) != \
                    " ".join(str(m.get("statement", "")).split()):
                hold.append(f"changes the statement of {key} {nid}")
            if n.get("status") in FROZEN_STATUS and m.get("status") != n.get("status"):
                hold.append(f"changes {nid} from {n['status']} to {m.get('status')}")
        for nid, m in new.items():
            if nid not in old:
                adds.append(f"new {key} {nid}")
            proved = key == "node" and m.get("status") == "PROVED" and m.get("kind", "prove") \
                == "prove" and old.get(nid, {}).get("status") != "PROVED"
            lean_best = key == "board" and m.get("best_evidence") == "lean" and (
                m.get("best") != old.get(nid, {}).get("best"))
            if (proved or lean_best) and m.get("lean_decl") and not decl_exists(m["lean_decl"]):
                hold.append(f"{nid} cites lean_decl {m['lean_decl']}, which does not exist")
            if proved and not m.get("lean_decl") and not (
                    m.get("lean_file") and show(root, head, m["lean_file"]) is not None):
                hold.append(f"{nid} is marked PROVED without a lean_decl or an existing lean_file")
    if any(p.startswith("frontier/") for p in paths):
        adds.append("frontier update")
    if not adds:
        hold.append("adds no Lean declaration and changes nothing under frontier/")
    return hold, adds


def report(hold: list[str], adds: list[str]) -> str:
    if not hold:
        return "PASS: may merge without review once CI passes.\nAdds: " + "; ".join(adds)
    return ("HOLD: an owner must review this PR (it is not rejected).\n" +
            "\n".join(f"  - {h}" for h in hold) +
            ("\nAdds: " + "; ".join(adds) if adds else ""))


def self_test() -> int:
    with tempfile.TemporaryDirectory() as tmp:
        r = pathlib.Path(tmp)

        def commit(files: dict[str, str | None]) -> str:
            for name, text in files.items():
                f = r / name
                if text is None:
                    f.unlink()
                    continue
                f.parent.mkdir(parents=True, exist_ok=True)
                f.write_text(text, encoding="utf-8")
            git(r, "add", "-A")
            git(r, "-c", "user.name=t", "-c", "user.email=t@t", "commit", "-qm", "x")
            return git(r, "rev-parse", "HEAD").strip()

        git(r, "init", "-q")
        node = '[[node]]\nid = "N1"\nstatus = "OPEN_SUBGOAL"\nstatement = "S"\n'
        base = commit({"problem.toml": '[problem]\nlean_root = "P"\n',
                       "P.lean": "import P.A\n",
                       "P/A.lean": "namespace P\n/-- doc -/\ntheorem t : 1 = 1 := rfl\n"
                                   "def d := 1\nend P\n",
                       "frontier/FRONTIER.toml": node})
        cases = {
            "new theorem, imported": ({"P/B.lean": "theorem u : 2 = 2 := by rfl\n",
                                       "P.lean": "import P.A\nimport P.B\n"}, []),
            "new proof of same statement": ({"P/A.lean": "namespace P\ntheorem t : 1 = 1 := by\n"
                                             "  rfl\ndef d := 1\ntheorem v : True := trivial\n"
                                             "end P\n"}, []),
            "frontier status": ({"frontier/FRONTIER.toml": node.replace("OPEN_SUBGOAL",
                                                                        "PARTIAL")}, []),
            "statement changed": ({"P/A.lean": "namespace P\ntheorem t : True := trivial\n"
                                   "def d := 1\nend P\n"}, ["statement of P.t"]),
            "made public": ({"P/A.lean": "namespace P\n@[simp] public theorem t : 1 = 1 := rfl\n"
                             "def d := 1\ntheorem v : True := trivial\nend P\n"}, []),
            "def changed": ({"P/A.lean": "namespace P\ntheorem t : 1 = 1 := rfl\ndef d := 2\n"
                             "end P\n"}, ["definition of P.d"]),
            "decl removed": ({"P/A.lean": "namespace P\ndef d := 1\nend P\n"}, ["renames"]),
            "not imported": ({"P/C.lean": "theorem w : 3 = 3 := rfl\n"}, ["not imported"]),
            "axiom": ({"P/A.lean": "namespace P\ntheorem t : 1 = 1 := rfl\ndef d := 1\n"
                       "axiom x : False\nend P\n"}, ["adds axiom P.x"]),
            "script": ({"scripts/x.py": "print(1)\n", "frontier/FRONTIER.toml": node + "\n"},
                       ["scripts/x.py"]),
            "docs only": ({"docs/a.md": "hi\n"}, ["adds no Lean"]),
            "proved without decl": ({"frontier/FRONTIER.toml": node.replace(
                "OPEN_SUBGOAL", "PROVED") + 'lean_decl = "nope"\n'}, ["does not exist"]),
            "proved with decl": ({"frontier/FRONTIER.toml": node.replace(
                "OPEN_SUBGOAL", "PROVED") + 'lean_decl = "t"\n'}, []),
            "goalposts": ({"frontier/FRONTIER.toml": node.replace('"S"', '"T"')},
                          ["statement of node N1"]),
            "deleted": ({"P/A.lean": None, "P.lean": ""}, ["deletes P/A.lean"]),
        }
        bad = []
        for label, (files, expect) in cases.items():
            git(r, "checkout", "-q", "-B", "t", base)
            head = commit(files)
            hold, _ = evaluate(r, base, head)
            text = " | ".join(hold)
            if (not expect and hold) or any(e not in text for e in expect) or (expect and not hold):
                bad.append(f"{label}: {text or 'PASS'}")
    print("PASS: gate.py passes additions and holds goalpost moves." if not bad
          else "FAIL: gate.py\n  " + "\n  ".join(bad), file=sys.stdout if not bad else sys.stderr)
    return 0 if not bad else 1


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("base", nargs="?")
    ap.add_argument("head", nargs="?")
    ap.add_argument("--self-test", action="store_true")
    args = ap.parse_args()
    if args.self_test:
        return self_test()
    if not (args.base and args.head):
        ap.error("BASE and HEAD are required")
    hold, adds = evaluate(REPO_ROOT, args.base, args.head)
    text = report(hold, adds)
    print(text)
    summary = os.environ.get("GITHUB_STEP_SUMMARY")
    if summary:
        with open(summary, "a", encoding="utf-8") as fh:
            fh.write("## Merge gate\n\n```\n" + text + "\n```\n")
    return 1 if hold else 0


if __name__ == "__main__":
    sys.exit(main())
