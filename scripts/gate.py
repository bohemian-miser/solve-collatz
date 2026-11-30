#!/usr/bin/env python3
"""Decide whether a pull request may merge without a human reading it.

CI (`verify`) already proves the Lean builds with standard axioms. This gate checks what the build
cannot: that the PR does not move the goalposts, and that it adds something. It reads the two
commits with git only and runs none of the PR's code. The `gate` workflow runs the copy of this
script on `main`, so a PR cannot change the rules it is judged by.

PASS needs all of:
  * every changed path is under the Lean root, `frontier/`, `docs/` or `search/` (not
    `search/ci_checks.sh`, `frontier/DIRECTIONS.toml`, `frontier/BARRIERS.md`,
    `frontier/PRIOR_WORK.toml`, or `bridge/`), and no file is deleted;
  * under `search/`, only `search/logs/*.json`, `*.md`, and `*.txt` may merge without review;
  * existing `.lean` files are not modified, except `<lean_root>.lean` where only adding `import`
    lines is allowed;
  * every newly added `.lean` file under `<lean_root>/` is imported by `<lean_root>.lean` (unless
    `lakefile.toml` uses `globs`) and contains at least one non-`private`, `/-- ... -/`-documented
    `theorem` or `lemma` whose conclusion is not bare `True`;
  * no Lean declaration is removed or renamed, no theorem or lemma statement changes, and no
    def, structure or other non-proof declaration changes its body;
  * no `axiom` is added;
  * no frontier node or board is removed, no node or board `statement` changes, no PROVED or
    REFUTED node changes status, no node transitions to PROVED or REFUTED, and no board changes
    `best` or `best_here` (goal claims and scoreboard records always require human review);
  * the PR adds a Lean declaration or changes a file under `frontier/`;
  * at most `max_files` files (default 10) and `max_added_lines` added lines (default 1000,
    configured via `[gate]` in `problem.toml`).

Anything else is HOLD: an owner reviews it and merges by hand. HOLD is not a rejection.

Usage:
  python3 scripts/gate.py BASE_SHA HEAD_SHA
  python3 scripts/gate.py --self-test
"""

from __future__ import annotations

import argparse
import difflib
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
DECL_WITH_PREFIX = re.compile(
    r"^(?P<prefix>(?:@\[[^\]]*\]\s*|(?:private|protected|noncomputable|public|partial|unsafe)\s+)*)"
    r"(?P<kind>theorem|lemma|def|abbrev|structure|inductive|class|instance|opaque|axiom)"
    r"\s+(?P<name>[^\s:({\[]+)",
    re.M,
)
STOP = re.compile(r"^(?:namespace|end|section|open|variable|set_option|universe|#)\b", re.M)
NS = re.compile(r"^(namespace|end)\s+([A-Za-z0-9_.]+)\s*$", re.M)
IMPORT_LINE = re.compile(r"^(?:public\s+)?import\s+[A-Za-z0-9_.]+$")
PROOF_KINDS = {"theorem", "lemma"}
FROZEN_STATUS = {"PROVED", "REFUTED"}
DEFAULT_HELD_PATHS = [
    "search/ci_checks.sh",
    "frontier/DIRECTIONS.toml",
    "frontier/BARRIERS.md",
    "frontier/PRIOR_WORK.toml",
    "bridge/",
]
OPEN_BRACKETS = set("({[⦃")
CLOSE_BRACKETS = set(")}]⦄")


def git(root: pathlib.Path, *args: str) -> str:
    return subprocess.run(["git", *args], cwd=root, capture_output=True, text=True,
                          check=True).stdout


def show(root: pathlib.Path, rev: str, path: str) -> str | None:
    res = subprocess.run(["git", "show", f"{rev}:{path}"], cwd=root, capture_output=True,
                         text=True)
    return res.stdout if res.returncode == 0 else None


def strip_comments(text: str) -> str:
    """Strip Lean 4 `--` line comments and nested `/- ... -/` block comments, preserving newlines."""
    out: list[str] = []
    i, n, depth = 0, len(text), 0
    while i < n:
        if depth == 0 and text.startswith("--", i):
            j = text.find("\n", i)
            if j == -1:
                break
            out.append("\n")
            i = j + 1
        elif text.startswith("/-", i):
            depth += 1
            i += 2
        elif depth > 0 and text.startswith("-/", i):
            depth -= 1
            i += 2
        elif depth > 0:
            if text[i] == "\n":
                out.append("\n")
            i += 1
        else:
            out.append(text[i])
            i += 1
    return "".join(out)


def barrel_only_adds_imports(before_text: str, after_text: str) -> bool:
    """Return True iff `after_text` only inserts `import` / `public import` lines into `before_text`."""
    old_lines = before_text.splitlines()
    new_lines = after_text.splitlines()
    sm = difflib.SequenceMatcher(None, old_lines, new_lines)
    for tag, _i1, _i2, j1, j2 in sm.get_opcodes():
        if tag == "equal":
            continue
        if tag != "insert":
            return False
        for line in new_lines[j1:j2]:
            if not IMPORT_LINE.fullmatch(line.rstrip()):
                return False
    return True


def allowed_search_path(path: str) -> bool:
    """Under `search/`, only data logs (`search/logs/*.json`) and docs (`*.md`, `*.txt`) auto-merge."""
    if not path.startswith("search/"):
        return True
    if path.startswith("search/logs/") and path.endswith(".json"):
        return True
    return path.endswith(".md") or path.endswith(".txt")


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
    out: dict[str, dict] = {}
    for entry in tomllib.loads(text).get(key, []):
        nid = entry.get("id")
        if not nid:
            continue
        if nid in out:
            raise ValueError(f"duplicate {key} id {nid!r}")
        out[nid] = entry
    return out


def blank_comments_and_collect_docs(text: str) -> tuple[str, list[tuple[int, int, str]]]:
    """Blank Lean comments preserving character offsets, and return top-level `/-- ... -/` docs."""
    out = list(text)
    docs: list[tuple[int, int, str]] = []
    i, n = 0, len(text)
    while i < n:
        if text[i] == '"':
            i += 1
            while i < n:
                if text[i] == "\\":
                    i += 2
                elif text[i] == '"':
                    i += 1
                    break
                else:
                    i += 1
            continue
        if text.startswith("--", i):
            while i < n and text[i] != "\n":
                out[i] = " "
                i += 1
            continue
        if text.startswith("/-", i):
            start = i
            is_doc = text.startswith("/--", i) and not text.startswith("/---", i)
            depth = 1
            out[i] = out[i + 1] = " "
            i += 2
            while i < n and depth > 0:
                if text.startswith("/-", i):
                    depth += 1
                    out[i] = out[i + 1] = " "
                    i += 2
                elif text.startswith("-/", i):
                    depth -= 1
                    out[i] = out[i + 1] = " "
                    i += 2
                else:
                    if text[i] != "\n":
                        out[i] = " "
                    i += 1
            if is_doc and depth == 0:
                docs.append((start, i, text[start + 3:i - 2]))
            continue
        i += 1
    return "".join(out), docs


def _split_decl_stmt(raw_decl: str) -> str:
    """Return the theorem/lemma header before top-level `:=` or pattern-match `|`."""
    depth, i, n = 0, 0, len(raw_decl)
    while i < n:
        ch = raw_decl[i]
        if ch in OPEN_BRACKETS:
            depth += 1
        elif ch in CLOSE_BRACKETS and depth > 0:
            depth -= 1
        elif depth == 0:
            if raw_decl.startswith(":=", i):
                return raw_decl[:i]
            if ch == "|" and (i == 0 or raw_decl[i - 1] in "\n \t"):
                line_start = raw_decl.rfind("\n", 0, i)
                if line_start != -1 and raw_decl[line_start + 1:i].strip() == "":
                    return raw_decl[:line_start]
        i += 1
    return raw_decl


def _strip_outer_parens(expr: str) -> str:
    """Strip matching outer parentheses around `expr`."""
    while expr.startswith("(") and expr.endswith(")"):
        depth, balanced = 0, True
        for idx, ch in enumerate(expr):
            if ch in OPEN_BRACKETS:
                depth += 1
            elif ch in CLOSE_BRACKETS:
                depth -= 1
            if depth == 0 and idx < len(expr) - 1:
                balanced = False
                break
        if not balanced or depth != 0:
            break
        expr = expr[1:-1].strip()
    return expr


def _find_top_level(expr: str, needles: tuple[str, ...]) -> tuple[int, int] | None:
    """Return (index, length) of the first needle at bracket depth 0, or None."""
    depth, i, n = 0, 0, len(expr)
    while i < n:
        ch = expr[i]
        if ch in OPEN_BRACKETS:
            depth += 1
        elif ch in CLOSE_BRACKETS and depth > 0:
            depth -= 1
        elif depth == 0:
            for needle in needles:
                if expr.startswith(needle, i):
                    if needle == "->" and i > 0 and expr[i - 1] == "<":
                        continue
                    return i, len(needle)
        i += 1
    return None


def statement_conclusion(stmt: str) -> str:
    """Extract the peeled conclusion of a Lean theorem/lemma statement."""
    colon = _find_top_level(stmt, (":",))
    if colon is None:
        return ""
    expr = " ".join(stmt[colon[0] + 1:].split())
    while True:
        expr = _strip_outer_parens(expr.strip())
        m = re.match(r"^(?:∀\s*|forall\b\s*)", expr)
        if m:
            comma = _find_top_level(expr[m.end():], (",",))
            if comma is not None:
                expr = expr[m.end() + comma[0] + 1:].strip()
                continue
        arrow = _find_top_level(expr, ("→", "->"))
        if arrow is not None:
            expr = expr[arrow[0] + arrow[1]:].strip()
            continue
        break
    expr = re.sub(r"\s*:\s*Prop$", "", expr).strip()
    return _strip_outer_parens(expr)


def has_documented_nontrivial_theorem(text: str) -> bool:
    """Return True iff `text` has >= 1 documented non-private theorem/lemma not concluding `True`."""
    code, docs = blank_comments_and_collect_docs(text)
    stops = [m.start() for m in STOP.finditer(code)]
    matches = list(DECL_WITH_PREFIX.finditer(code))
    starts = [m.start() for m in matches]
    doc_idx = 0
    for m in matches:
        while doc_idx + 1 < len(docs) and docs[doc_idx + 1][1] <= m.start():
            doc_idx += 1
        if m.group("kind") not in PROOF_KINDS:
            continue
        if re.search(r"\bprivate\b", m.group("prefix")):
            continue
        if not docs or docs[doc_idx][1] > m.start():
            continue
        _, d_end, d_body = docs[doc_idx]
        if code[d_end:m.start()].strip() or not d_body.strip("- \t\r\n"):
            continue
        end = min([s for s in starts + stops if s > m.start()] + [len(code)])
        stmt = _split_decl_stmt(code[m.start("kind"):end])
        conc = statement_conclusion(stmt)
        if conc and conc != "True":
            return True
    return False


def config(root: pathlib.Path, rev: str) -> dict:
    cfg = tomllib.loads(show(root, rev, "problem.toml") or "")
    gate = cfg.get("gate", {})
    lean_root = cfg.get("problem", {}).get("lean_root", "Problem")
    return {"lean_root": lean_root,
            "allowed": gate.get("auto_paths", [f"{lean_root}/", f"{lean_root}.lean", "frontier/",
                                               "docs/", "search/"]),
            "held": gate.get("held_paths", DEFAULT_HELD_PATHS),
            "max_files": gate.get("max_files", 10),
            "max_added_lines": gate.get("max_added_lines", 1000)}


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
        is_held = any(p == h or p.startswith(h) for h in cfg["held"])
        if is_held or not any(p == a or p.startswith(a) for a in cfg["allowed"]):
            hold.append(f"changes {p}, which needs review")
        elif p.startswith("search/") and not allowed_search_path(p):
            hold.append(f"changes search code/config {p}, which needs review")
        if p.endswith(".lean") and not status.startswith("D"):
            if p == f"{lean_root}.lean":
                if not barrel_only_adds_imports(show(root, base, p) or "", show(root, head, p) or ""):
                    hold.append(f"edits {p} beyond adding import lines, which needs review")
            elif not status.startswith("A"):
                hold.append(f"modifies existing Lean file {p}, which needs review")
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
    new_decls: set[str] = set()
    for name, (kind, _) in after.items():
        if name not in before:
            if kind == "axiom":
                hold.append(f"adds axiom {name}")
            else:
                adds.append(f"{kind} {name}")
                new_decls.add(name)
    lakefile = show(root, head, "lakefile.toml") or ""
    barrel = show(root, head, f"{lean_root}.lean") or ""
    for status, *rest in rows:
        p = rest[-1]
        if status.startswith("A") and p.startswith(f"{lean_root}/") and p.endswith(".lean"):
            if "globs" not in lakefile:
                mod = p[:-5].replace("/", ".")
                if not re.search(rf"^(?:public\s+)?import\s+{re.escape(mod)}\s*$", barrel, re.M):
                    hold.append(f"new file {p} is not imported by {lean_root}.lean, so CI skips it")
            if not has_documented_nontrivial_theorem(show(root, head, p) or ""):
                hold.append(
                    f"new file {p} lacks a documented (/-- ... -/) non-private theorem/lemma "
                    "with a non-True conclusion"
                )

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

    def is_new_decl(name: str) -> bool:
        return name in new_decls or any(n.endswith("." + name) for n in new_decls)

    for path, key in (("frontier/FRONTIER.toml", "node"), ("frontier/SCOREBOARDS.toml", "board")):
        if path not in paths:
            continue
        try:
            old = node_map(show(root, base, path), key)
            new = node_map(show(root, head, path), key)
        except (tomllib.TOMLDecodeError, ValueError) as exc:
            hold.append(f"{path} is invalid: {exc}")
            continue
        for nid, n in old.items():
            m = new.get(nid)
            if m is None:
                hold.append(f"removes {key} {nid}")
                continue
            if " ".join(str(n.get("statement", "")).split()) != \
                    " ".join(str(m.get("statement", "")).split()):
                hold.append(f"changes the statement of {key} {nid}")
            if key == "board" and "better" in n and n.get("better") != m.get("better"):
                hold.append(f"changes better direction of board {nid}")
            if n.get("status") in FROZEN_STATUS and m.get("status") != n.get("status"):
                hold.append(f"changes {nid} from {n['status']} to {m.get('status')}")
        for nid, m in new.items():
            if nid not in old:
                adds.append(f"new {key} {nid}")
            old_n = old.get(nid, {})
            if key == "node":
                new_status = m.get("status")
                if new_status in FROZEN_STATUS and old_n.get("status") != new_status:
                    if new_status == "PROVED" and m.get("kind", "prove") == "prove":
                        decl = m.get("lean_decl")
                        if decl:
                            if not decl_exists(decl):
                                hold.append(f"{nid} cites lean_decl {decl}, which does not exist")
                            elif not is_new_decl(decl):
                                hold.append(
                                    f"{nid} cites pre-existing lean_decl {decl}, not added by this PR"
                                )
                        elif not (m.get("lean_file") and show(root, head, m["lean_file"]) is not None):
                            hold.append(f"{nid} is marked PROVED without a lean_decl or an existing lean_file")
                    hold.append(f"{nid} transitions to {new_status}, which needs human review to verify the claim")
            else:
                best_changed = nid in old and (
                    m.get("best") != old_n.get("best") or m.get("best_here") != old_n.get("best_here")
                )
                new_lean_board = nid not in old and m.get("best_evidence") == "lean"
                if best_changed or new_lean_board:
                    decl = m.get("lean_decl")
                    if m.get("best_evidence") == "lean" and decl:
                        if not decl_exists(decl):
                            hold.append(f"{nid} cites lean_decl {decl}, which does not exist")
                        elif not is_new_decl(decl):
                            hold.append(
                                f"{nid} cites pre-existing lean_decl {decl}, not added by this PR"
                            )
                    if best_changed:
                        hold.append(
                            f"board {nid} changes best/best_here, which needs human review to verify the claim"
                        )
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
        board = ('[[board]]\nid = "B1"\nbetter = "lower"\nbest = "10"\n'
                 'best_evidence = "cited"\nstatement = "SB"\n')
        base = commit({
            "problem.toml": '[problem]\nlean_root = "P"\n',
            "P.lean": "import P.A\n",
            "P/A.lean": "namespace P\n/-- doc -/\ntheorem t : 1 = 1 := rfl\ndef d := 1\nend P\n",
            "frontier/FRONTIER.toml": node,
            "frontier/SCOREBOARDS.toml": board,
            "frontier/DIRECTIONS.toml": '[[direction]]\nid = "D1"\nshare = 1\n',
            "frontier/BARRIERS.md": "# Barriers\n",
            "frontier/PRIOR_WORK.toml": '[[work]]\nid = "W1"\nstatus = "SCANNED"\n',
            "search/engine.py": "def run():\n    return 0\n",
        })
        cases = {
            "new theorem, imported": (
                {"P/B.lean": "/-- Prove 2 = 2. -/\ntheorem u : 2 = 2 := by rfl\n",
                 "P.lean": "import P.A\nimport P.B\n"},
                [],
            ),
            "clean documented new lean file": (
                {"P/Clean.lean": "/-- Addition with zero on the right. -/\n"
                                 "theorem add_zero_eq (n : Nat) : n + 0 = n := Nat.add_zero n\n",
                 "P.lean": "import P.A\nimport P.Clean\n"},
                [],
            ),
            "undocumented new lean file": (
                {"P/Undoc.lean": "theorem u (n : Nat) : n + 0 = n := Nat.add_zero n\n",
                 "P.lean": "import P.A\nimport P.Undoc\n"},
                ["lacks a documented"],
            ),
            "private-only new lean file": (
                {"P/Priv.lean": "/-- Private helper only. -/\n"
                                "private theorem u (n : Nat) : n + 0 = n := Nat.add_zero n\n",
                 "P.lean": "import P.A\nimport P.Priv\n"},
                ["lacks a documented"],
            ),
            "True-only new lean file": (
                {"P/Triv.lean": "/-- Vacuous theorem. -/\n"
                                "theorem junk (n : Nat) : n > 0 → True := fun _ => trivial\n",
                 "P.lean": "import P.A\nimport P.Triv\n"},
                ["non-True conclusion"],
            ),
            "bridge lakefile edited": (
                {"bridge/lakefile.toml": 'name = "bridge"\n',
                 "frontier/FRONTIER.toml": node.replace("OPEN_SUBGOAL", "PARTIAL")},
                ["bridge/lakefile.toml"],
            ),
            "too many files": (
                {**{f"docs/f{i}.md": f"note {i}\n" for i in range(10)},
                 "frontier/FRONTIER.toml": node.replace("OPEN_SUBGOAL", "PARTIAL")},
                ["too large for unreviewed merge"],
            ),
            "too many added lines": (
                {"docs/big.md": "".join(f"line {i}\n" for i in range(1005)),
                 "frontier/FRONTIER.toml": node.replace("OPEN_SUBGOAL", "PARTIAL")},
                ["too large for unreviewed merge"],
            ),
            "frontier status PARTIAL": (
                {"frontier/FRONTIER.toml": node.replace("OPEN_SUBGOAL", "PARTIAL")},
                [],
            ),
            "search log with frontier update": (
                {"search/logs/run.json": "{}\n",
                 "frontier/FRONTIER.toml": node.replace("OPEN_SUBGOAL", "PARTIAL")},
                [],
            ),
            "nested comment spoof": (
                {"P/B.lean": "/- outer\n/- inner -/\ntheorem spoof : True := trivial\n-/\n",
                 "P.lean": "import P.A\nimport P.B\n"},
                ["adds no Lean"],
            ),
            "line comment before block comment axiom": (
                {"P/B.lean": "-- /-\naxiom evil : False\n-- -/\n",
                 "P.lean": "import P.A\nimport P.B\n"},
                ["adds axiom evil"],
            ),
            "new file axiom": (
                {"P/B.lean": "axiom x : False\n",
                 "P.lean": "import P.A\nimport P.B\n"},
                ["adds axiom x"],
            ),
            "edit existing lean macro": (
                {"P/A.lean": "namespace P\nlocal macro \"x\" : term => `(1)\n"
                             "theorem t : 1 = 1 := rfl\ndef d := 1\nend P\n"},
                ["modifies existing Lean file P/A.lean"],
            ),
            "new proof of same statement on existing file": (
                {"P/A.lean": "namespace P\ntheorem t : 1 = 1 := by\n  rfl\ndef d := 1\n"
                             "theorem v : True := trivial\nend P\n"},
                ["modifies existing Lean file P/A.lean"],
            ),
            "statement changed": (
                {"P/A.lean": "namespace P\ntheorem t : True := trivial\ndef d := 1\nend P\n"},
                ["modifies existing Lean file P/A.lean", "statement of P.t"],
            ),
            "def changed": (
                {"P/A.lean": "namespace P\ntheorem t : 1 = 1 := rfl\ndef d := 2\nend P\n"},
                ["modifies existing Lean file P/A.lean", "definition of P.d"],
            ),
            "decl removed": (
                {"P/A.lean": "namespace P\ndef d := 1\nend P\n"},
                ["modifies existing Lean file P/A.lean", "renames"],
            ),
            "barrel non-import edit": (
                {"P/B.lean": "theorem u : 2 = 2 := rfl\n",
                 "P.lean": "import P.A\nimport P.B\ntheorem bad : True := trivial\n"},
                ["beyond adding import lines"],
            ),
            "barrel deletes import": (
                {"P/B.lean": "theorem u : 2 = 2 := rfl\n",
                 "P.lean": "import P.B\n"},
                ["beyond adding import lines"],
            ),
            "not imported": (
                {"P/C.lean": "theorem w : 3 = 3 := rfl\n"},
                ["not imported"],
            ),
            "directions edited": (
                {"frontier/DIRECTIONS.toml": '[[direction]]\nid = "D1"\nshare = 99\n'},
                ["frontier/DIRECTIONS.toml"],
            ),
            "barriers edited": (
                {"frontier/BARRIERS.md": "# Weakened\n"},
                ["frontier/BARRIERS.md"],
            ),
            "prior work edited": (
                {"frontier/PRIOR_WORK.toml": '[[work]]\nid = "W1"\nstatus = "BUILDS_AUDITED"\n'},
                ["frontier/PRIOR_WORK.toml"],
            ),
            "proved without decl": (
                {"frontier/FRONTIER.toml": node.replace("OPEN_SUBGOAL", "PROVED") + 'lean_decl = "nope"\n'},
                ["does not exist", "human review"],
            ),
            "proved with pre-existing decl": (
                {"frontier/FRONTIER.toml": node.replace("OPEN_SUBGOAL", "PROVED") + 'lean_decl = "t"\n'},
                ["pre-existing", "human review"],
            ),
            "proved with fake True decl": (
                {"P/Fake.lean": "theorem fake : True := trivial\n",
                 "P.lean": "import P.A\nimport P.Fake\n",
                 "frontier/FRONTIER.toml": node.replace("OPEN_SUBGOAL", "PROVED") + 'lean_decl = "fake"\n'},
                ["human review"],
            ),
            "refuted node": (
                {"frontier/FRONTIER.toml": node.replace("OPEN_SUBGOAL", "REFUTED")},
                ["human review"],
            ),
            "scoreboard best changed": (
                {"frontier/SCOREBOARDS.toml": board.replace('"10"', '"5"')},
                ["best/best_here"],
            ),
            "scoreboard best_here changed": (
                {"P/B.lean": "theorem u : True := trivial\n",
                 "P.lean": "import P.A\nimport P.B\n",
                 "frontier/SCOREBOARDS.toml": board + 'best_here = { value = "5", lean_decl = "u" }\n'},
                ["best/best_here"],
            ),
            "search engine edited": (
                {"search/engine.py": "def run():\n    return 1\n",
                 "frontier/FRONTIER.toml": node.replace("OPEN_SUBGOAL", "PARTIAL")},
                ["search/engine.py"],
            ),
            "search code added": (
                {"search/hunter.py": "print(1)\n",
                 "frontier/FRONTIER.toml": node.replace("OPEN_SUBGOAL", "PARTIAL")},
                ["search/hunter.py"],
            ),
            "script": (
                {"scripts/x.py": "print(1)\n", "frontier/FRONTIER.toml": node + "\n"},
                ["scripts/x.py"],
            ),
            "docs only": (
                {"docs/a.md": "hi\n"},
                ["adds no Lean"],
            ),
            "goalposts": (
                {"frontier/FRONTIER.toml": node.replace('"S"', '"T"')},
                ["statement of node N1"],
            ),
            "deleted": (
                {"P/A.lean": None, "P.lean": ""},
                ["deletes P/A.lean"],
            ),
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
