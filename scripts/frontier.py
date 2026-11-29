#!/usr/bin/env python3
"""Pick work from the frontier and turn a node into a prompt any chatbot can work from.

Reads `frontier/FRONTIER.toml`, `frontier/DIRECTIONS.toml`, `frontier/PRIOR_WORK.toml`,
`frontier/SCOREBOARDS.toml` and `frontier/attempts/<BOARD_ID>.toml`.

  validate        check nodes, directions, prior-work links, boards and attempts; exit 1 on errors
  next            suggest one open node or active board, sampling directions by their `share`
  packet NODE     print a self-contained task prompt for NODE: goal, Lean statement, the context
                  files inlined, the rules, and what to send back. Paste it into any chat model.
  board BOARD     the same for a scoreboard: current best, the statement to beat, and the
                  attempts log with proved limits first

Usage:
  python3 scripts/frontier.py validate
  python3 scripts/frontier.py next [--mode explore|exploit] [--size chat] [--seed N]
  python3 scripts/frontier.py packet KNOWN-001 > task.md
  python3 scripts/frontier.py board EXAMPLE-BOUND > task.md
  python3 scripts/frontier.py --self-test
"""

from __future__ import annotations

import argparse
import fractions
import pathlib
import random
import re
import sys
import tempfile
import tomllib

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import claims as claims_mod  # noqa: E402

REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent
STATUSES = {"PROVED", "PARTIAL", "OPEN_SUBGOAL", "IN_PROGRESS", "REFUTED", "BARRIER_BLOCKED"}
IMPORTABLE = {"yes", "no", "needs-mathlib", "unknown"}
KINDS = {"prove", "import", "scout", "tooling", "search", "review"}
SIZES = {"chat", "repo", "compute"}
MODES = {"exploit", "explore"}
BETTER = {"higher", "lower"}
# Evidence for a board's best value or a history entry.
BEST_EVIDENCE = {"lean": "lean_decl", "cited": "prior_work", "claimed": "prior_work"}
# Evidence for a kept attempt. All but `note` are Lean theorems and need `lean_decl`.
ATTEMPT_EVIDENCE = {"note", "counterexample", "nogo", "ceiling"}
PROVED_EVIDENCE = ATTEMPT_EVIDENCE - {"note"}
CONTEXT_CHAR_LIMIT = 60000  # whole packet
CHAT_CHAR_LIMIT = 25000  # packets for size = "chat" nodes
FILE_CHAR_LIMIT = 9000  # one file in full; longer files are shown as an outline


def load(root: pathlib.Path) -> dict:
    def read(name: str) -> dict:
        p = root / "frontier" / name
        return tomllib.loads(p.read_text(encoding="utf-8")) if p.exists() else {}

    cfg_path = root / "problem.toml"
    attempts = {}
    for p in sorted((root / "frontier" / "attempts").glob("*.toml")):
        attempts[p.stem] = tomllib.loads(p.read_text(encoding="utf-8")).get("attempt", [])
    return {
        "problem": tomllib.loads(cfg_path.read_text(encoding="utf-8")).get("problem", {})
        if cfg_path.exists() else {},
        "nodes": read("FRONTIER.toml").get("node", []),
        "directions": read("DIRECTIONS.toml").get("direction", []),
        "prior": read("PRIOR_WORK.toml").get("work", []),
        "boards": read("SCOREBOARDS.toml").get("board", []),
        "attempts": attempts,
        "packet": tomllib.loads(cfg_path.read_text(encoding="utf-8")).get("packet", {})
        if cfg_path.exists() else {},
        "claims": claims_mod.active(root) if root == REPO_ROOT else {},
    }


def is_value(text) -> bool:
    """True for a number or fraction written as a string, such as `0.84` or `3/4`."""
    try:
        fractions.Fraction(str(text).strip())
        return True
    except (ValueError, ZeroDivisionError):
        return False


def lean_decls(root: pathlib.Path, lean_root: str) -> set[str]:
    """Short names of `theorem`/`lemma`/`def` declarations under the Lean library."""
    decl = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable)\s+)*"
                      r"(?:theorem|lemma|def)\s+(\S+)", re.M)
    names: set[str] = set()
    for p in (root / lean_root).rglob("*.lean"):
        if ".lake" not in p.parts:
            names.update(decl.findall(p.read_text(encoding="utf-8")))
    return names


def validate_boards(data: dict, root: pathlib.Path = REPO_ROOT) -> tuple[list[str], list[str]]:
    """Check SCOREBOARDS.toml and frontier/attempts/*.toml."""
    errors, warnings = [], []
    dirs = {d["id"] for d in data["directions"]}
    prior = {w["id"] for w in data["prior"]}
    known = lean_decls(root, data["problem"].get("lean_root", "Problem"))

    def check_decl(where: str, name: str) -> None:
        if name.split(".")[-1] not in known:
            warnings.append(f"{where}: lean_decl {name} not found in the Lean library")

    def check_evidence(where: str, entry: dict, key: str = "evidence") -> None:
        ev = entry.get(key)
        if ev not in BEST_EVIDENCE:
            errors.append(f"{where}: {key} must be one of {sorted(BEST_EVIDENCE)}")
            return
        field = BEST_EVIDENCE[ev]
        if field not in entry:
            errors.append(f"{where}: {key} = {ev!r} needs `{field}`")
        elif field == "prior_work" and entry[field] not in prior:
            errors.append(f"{where}: prior_work {entry[field]!r} not in PRIOR_WORK.toml")
        elif field == "lean_decl":
            check_decl(where, entry[field])

    ids = [b.get("id") for b in data["boards"]]
    for b in data["boards"]:
        bid = b.get("id")
        for key in ("id", "title", "direction", "better", "statement", "best", "best_evidence"):
            if key not in b:
                errors.append(f"board {bid}: missing `{key}`")
        if ids.count(bid) > 1:
            errors.append(f"board {bid}: duplicate id")
        if "direction" in b and b["direction"] not in dirs:
            errors.append(f"board {bid}: unknown direction {b['direction']!r}")
        if "better" in b and b["better"] not in BETTER:
            errors.append(f"board {bid}: better must be one of {sorted(BETTER)}")
        if "best" in b and not is_value(b["best"]):
            errors.append(f"board {bid}: best {b['best']!r} is not a number or fraction")
        if "best_evidence" in b:
            check_evidence(f"board {bid}", b, "best_evidence")
        for i, h in enumerate(b.get("history", [])):
            where = f"board {bid} history[{i}]"
            if not is_value(h.get("value")):
                errors.append(f"{where}: value {h.get('value')!r} is not a number or fraction")
            check_evidence(where, h)
    for bid, attempts in data["attempts"].items():
        if attempts and bid not in ids:
            errors.append(f"attempts/{bid}.toml: no board {bid} in SCOREBOARDS.toml")
        for i, a in enumerate(attempts):
            where = f"attempts/{bid}.toml attempt[{i}]"
            for key in ("approach", "stopped_at", "evidence", "date", "by"):
                if key not in a:
                    errors.append(f"{where}: missing `{key}`")
            ev = a.get("evidence")
            if ev is not None and ev not in ATTEMPT_EVIDENCE:
                errors.append(f"{where}: evidence must be one of {sorted(ATTEMPT_EVIDENCE)}")
            if ev in PROVED_EVIDENCE:
                if "lean_decl" not in a:
                    errors.append(f"{where}: evidence = {ev!r} needs `lean_decl`")
                else:
                    check_decl(where, a["lean_decl"])
            if a.get("value_reached") not in (None, "") and not is_value(a["value_reached"]):
                errors.append(f"{where}: value_reached {a['value_reached']!r} is not a number")
    return errors, warnings


def validate(data: dict, root: pathlib.Path = REPO_ROOT) -> tuple[list[str], list[str]]:
    errors, warnings = [], []
    dirs = {d["id"]: d for d in data["directions"]}
    prior = {w["id"] for w in data["prior"]}
    ids = [n["id"] for n in data["nodes"]]
    for d in data["directions"]:
        if d.get("mode") not in MODES:
            errors.append(f"direction {d['id']}: mode must be one of {sorted(MODES)}")
    for w in data["prior"]:
        for key in ("url", "status", "claims"):
            if key not in w:
                errors.append(f"prior work {w.get('id')}: missing `{key}`")
        if "importable" in w and w["importable"] not in IMPORTABLE:
            errors.append(f"prior work {w['id']}: importable must be one of {sorted(IMPORTABLE)}")
    for n in data["nodes"]:
        nid = n["id"]
        if ids.count(nid) > 1:
            errors.append(f"{nid}: duplicate id")
        if n.get("status") not in STATUSES:
            errors.append(f"{nid}: unknown status {n.get('status')!r}")
        for dep in n.get("needs", []):
            if dep not in ids:
                errors.append(f"{nid}: needs unknown node {dep}")
        if "direction" in n and n["direction"] not in dirs:
            errors.append(f"{nid}: unknown direction {n['direction']!r}")
        if "board" in n and n["board"] not in {b.get("id") for b in data["boards"]}:
            errors.append(f"{nid}: unknown board {n['board']!r}")
        bd = next((b for b in data["boards"] if b["id"] == n.get("board")), None)
        if bd and bd.get("status") == "closed" and n.get("status") == "OPEN_SUBGOAL":
            warnings.append(f"{nid}: open node on closed board {bd['id']}")
        f = n.get("lean_file")
        if f and not (root / f).exists():
            warnings.append(f"{nid}: lean_file {f} does not exist")
        if n.get("status") == "PARTIAL" and not n.get("goal"):
            warnings.append(f"{nid}: PARTIAL node has no `goal` saying what remains")
        if n.get("status") == "OPEN_SUBGOAL" and not n.get("goal"):
            msg = f"{nid}: open node has no `goal`; its task prompt will only have the title"
            (errors if n.get("size") == "chat" else warnings).append(msg)
        if "kind" in n and n["kind"] not in KINDS:
            errors.append(f"{nid}: kind must be one of {sorted(KINDS)}")
        if "size" in n and n["size"] not in SIZES:
            errors.append(f"{nid}: size must be one of {sorted(SIZES)}")
        for ref in n.get("prior_work", []):
            if ref not in prior:
                errors.append(f"{nid}: prior_work {ref!r} not in PRIOR_WORK.toml")
        for path in n.get("context", []):
            if not (REPO_ROOT / path).exists():
                warnings.append(f"{nid}: context file {path} does not exist")
        if n.get("status") == "OPEN_SUBGOAL":
            if "prior_work_checked" not in n:
                warnings.append(f"{nid}: open node has no `prior_work_checked` note")
            if dirs.get(n.get("direction"), {}).get("status", "active") != "active":
                warnings.append(f"{nid}: open node in retired direction {n['direction']}")
            if data["directions"] and "direction" not in n:
                warnings.append(f"{nid}: open node has no `direction`")
    board_errors, board_warnings = validate_boards(data, root)
    return errors + board_errors, warnings + board_warnings


def open_nodes(data: dict) -> list[dict]:
    """Ready open nodes, plus each active board as a node in its direction."""
    done = {n["id"] for n in data["nodes"] if n.get("status") == "PROVED"}
    ready = [n for n in data["nodes"] if n.get("status") in ("OPEN_SUBGOAL", "PARTIAL")
             and not n.get("owner_only")
             and all(dep in done for dep in n.get("needs", []))]
    ready += [dict(b, board=b["id"]) for b in data["boards"]
              if b.get("status", "active") == "active"]
    return ready


def suggest(data: dict, mode: str | None, size: str | None, rng: random.Random) -> dict | None:
    """Pick a direction with probability proportional to `share`, then a ready node or board in it.

    Directions marked `explore` keep getting work even when an `exploit` direction is ahead,
    so new approaches are tried. Nodes without a direction go in a pool weighted like the
    smallest direction share."""
    taken = data.get("claims", {})
    ready = [n for n in open_nodes(data) if (size is None or n.get("size", "repo") == size)
             and n["id"] not in taken]
    if not ready:
        return None
    dirs = [d for d in data["directions"] if d.get("status", "active") == "active"
            and (mode is None or d["mode"] == mode)]
    pools: list[tuple[float, list[dict]]] = []
    for d in dirs:
        nodes = [n for n in ready if n.get("direction") == d["id"]]
        if nodes:
            pools.append((float(d.get("share", 1)), nodes))
    loose = [n for n in ready if "direction" not in n]
    if loose and mode is None:
        pools.append((min([p[0] for p in pools], default=1.0), loose))
    if not pools:
        return None
    pool = rng.choices([p[1] for p in pools], weights=[p[0] for p in pools])[0]
    pool.sort(key=lambda n: n.get("priority", 0), reverse=True)
    top = [n for n in pool if n.get("priority", 0) == pool[0].get("priority", 0)]
    return rng.choice(top)


def intro(data: dict, task_id: str, title: str, kind: str = "prove") -> list[str]:
    prob = data["problem"]
    access = ("This task needs the sources it names (papers, outside repositories); without them, "
              "say what you could not check rather than answering from memory."
              if kind in ("review", "import") else
              "Everything you need is in this message; you do not need repository access.")
    return [f"# Task {task_id}: {title}", "",
            f"You are helping a public Lean 4 project ({prob.get('title', 'an open problem')}). "
            + access, ""]


def prior_lines(data: dict, refs: list[str]) -> list[str]:
    prior = {w["id"]: w for w in data["prior"]}
    if not refs:
        return []
    out = ["## Existing work to use, not redo", ""]
    for r in refs:
        w = prior.get(r)
        if not w:
            continue
        imp = f", importable: {w['importable']}" if w.get("importable") else ""
        out.append(f"- {w['url']}: {w['claims']} (status: {w['status']}{imp})")
        if w.get("notes"):
            note = w["notes"].strip()
            out.append(f"  Notes: {note[:600]}{'...' if len(note) > 600 else ''}")
        if w.get("quote"):
            out += ["", "  Exact statement:", "", "  ```", "  " + w["quote"].strip().replace(
                "\n", "\n  "), "  ```"]
    return out + [""]


def prior_index_lines(data: dict) -> list[str]:
    """One line per prior-work entry, for tasks that must check what is already known."""
    if not data["prior"]:
        return []
    out = ["## Known outside work (frontier/PRIOR_WORK.toml)", ""]
    out += [f"- {w['id']} ({w.get('status', '?')}): {w.get('claims', '')}" for w in data["prior"]]
    return out + [""]


DECL_START = re.compile(r"(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|public|partial)"
                        r"\s+)*(theorem|lemma|def|abbrev|structure|inductive|class|instance|example)\b")


def lean_outline(text: str) -> str:
    """A Lean file with theorem proofs replaced by `...`; definitions, structures and docstrings
    are kept whole, so a reader sees what every function computes."""
    out: list[str] = []
    mode = "keep"  # keep | header (theorem statement, until `:=`) | skip (proof body)
    in_comment = False
    for line in text.splitlines():
        top = bool(line) and not line[0].isspace()
        if in_comment:
            out.append(line)
            in_comment = "-/" not in line
            continue
        if top and line.startswith("/-"):
            out.append(line)
            in_comment = "-/" not in line[2:]
            mode = "keep"
            continue
        m = DECL_START.match(line) if top else None
        if m:
            mode = "header" if m.group(1) in ("theorem", "lemma", "instance", "example") else "keep"
        elif top:
            mode = "keep"
        if mode == "skip":
            continue
        out.append(line)
        if mode == "header" and ":=" in line:
            if line.rstrip().endswith((":= by", ":=")) or ":= by" in line:
                out.append("  ...")
            mode = "skip"
    return "\n".join(out)


def node_files(data: dict, node: dict) -> list[str]:
    """Context files for a node: its own file, the files of the nodes it needs, then `context`."""
    by_id = {n["id"]: n for n in data["nodes"]}
    files = [node.get("lean_file") or node.get("target_file") or ""]
    files += [by_id[d].get("lean_file", "") for d in node.get("needs", []) if d in by_id]
    files += node.get("context", [])
    return [f for f in dict.fromkeys(files) if f]


def doc_mentions(nid: str, root: pathlib.Path) -> list[str]:
    """Paragraphs in docs/*.md that mention the node id."""
    out = []
    for p in sorted((root / "docs").glob("*.md")):
        for para in p.read_text(encoding="utf-8").split("\n\n"):
            if re.search(rf"\b{re.escape(nid)}\b", para):
                out.append(f"From `{p.relative_to(root).as_posix()}`:\n\n{para.strip()}")
    return (["## What the docs say about this task", ""] + [m + "\n" for m in out]) if out else []


def context_lines(data: dict, paths: list[str], root: pathlib.Path,
                  budget: int = 0) -> list[str]:
    """`Challenge.lean` and the listed files. Files longer than FILE_CHAR_LIMIT are shown as an
    outline (declarations and docstrings, no proofs); the packet stops at CONTEXT_CHAR_LIMIT."""
    challenge = root / data["problem"].get("challenge_file", "Challenge.lean")
    files = list(dict.fromkeys(paths))
    if challenge.exists() and challenge.relative_to(root).as_posix() not in files:
        files.append(challenge.relative_to(root).as_posix())
    out: list[str] = []
    if files:
        out += ["## Context files", ""]
    budget = budget or CONTEXT_CHAR_LIMIT
    for rel in files:
        if not (root / rel).exists():
            continue
        text = (root / rel).read_text(encoding="utf-8")
        label = ""
        if len(text) > FILE_CHAR_LIMIT and rel.endswith(".lean"):
            text, label = lean_outline(text), " (outline: statements only, proofs omitted)"
        if len(text) > budget:
            out += [f"- `{rel}` omitted for space; ask for it if you need it.", ""]
            continue
        budget -= len(text)
        out += [f"### `{rel}`{label}", "", "```lean" if rel.endswith(".lean") else "```",
                text.rstrip(), "```", ""]
    return out


def rules_lines(data: dict) -> list[str]:
    return ["## Rules", "",
            f"- Lean 4, toolchain in `lean-toolchain`. Put declarations in namespace "
            f"`{data['problem'].get('namespace', 'Problem')}`.",
            "- No `sorry`, `admit`, `native_decide`, `set_option` or new axioms.",
            "- Proofs at most 50 lines, lines at most 100 characters, a `/-- -/` docstring on "
            "every public declaration.",
            "- Warnings fail the build (unused variables, deprecated lemmas, unused simp args).",
            "- If you cannot finish, say exactly which step fails and why. A precise dead end is "
            "useful; a confident wrong proof is not.", ""] + header_lines(data)


def header_lines(data: dict) -> list[str]:
    """How a new file should start, taken from `problem.toml` [packet] or the Challenge file."""
    pk = data.get("packet", {})
    if pk.get("file_header"):
        return ["## File header", "", "```lean", pk["file_header"].strip(), "```", ""]
    return []


def evidence_text(data: dict, entry: dict, key: str = "evidence") -> str:
    ev = entry.get(key, "?")
    prior = {w["id"]: w for w in data["prior"]}
    if ev == "lean":
        return f"proved in Lean: `{entry.get('lean_decl')}`"
    ref = prior.get(entry.get("prior_work"), {})
    return f"{ev}: {entry.get('prior_work')} {ref.get('url', '')}".rstrip()


def attempt_lines(data: dict, bid: str) -> list[str]:
    """The attempts log for a board, grouped by approach; groups with a proved limit first."""
    attempts = data["attempts"].get(bid, [])
    if not attempts:
        return ["## Attempts so far", "", "None recorded.", ""]
    groups: dict[str, list[dict]] = {}
    for a in attempts:
        groups.setdefault(a.get("approach", "?"), []).append(a)

    def proved(a: dict) -> bool:
        return a.get("evidence") in PROVED_EVIDENCE

    order = sorted(groups, key=lambda k: (not any(proved(a) for a in groups[k]), k))
    out = ["## Attempts so far", "",
           "Proved limits (`nogo`, `ceiling`, `counterexample`) are Lean theorems in the library: "
           "a new attempt must say how it gets around them.", ""]
    for k in order:
        out += [f"### `{k}` ({len(groups[k])})", ""]
        for a in sorted(groups[k], key=lambda a: not proved(a)):
            reached = f", reached {a['value_reached']}" if a.get("value_reached") else ""
            decl = f" `{a['lean_decl']}`" if a.get("lean_decl") else ""
            out.append(f"- {a.get('evidence')}{decl}{reached} ({a.get('date')}, {a.get('by')}): "
                       f"{a.get('stopped_at', '').strip()}")
        out.append("")
    return out


def nogo_lines(root: pathlib.Path) -> list[str]:
    """The no-go and ceiling shapes from frontier/BARRIERS.md, for board packets."""
    p = root / "frontier" / "BARRIERS.md"
    if not p.exists():
        return []
    text = p.read_text(encoding="utf-8")
    i = text.find("## No-go")
    if i < 0:
        return []
    j = text.find("\n## ", i + 3)
    return [text[i:j if j > 0 else len(text)].strip(), ""]


def best_lines(data: dict, board: dict) -> list[str]:
    unit = f" {board['unit']}" if board.get("unit") else ""
    out = [f"Current best: {board['best']}{unit} ({board['better']} is better), "
           f"{evidence_text(data, board, 'best_evidence')}."]
    here = board.get("best_here")
    if here and board.get("best_evidence") != "lean":
        out.append(f"Best proved in this repository: {here.get('value')} "
                   f"(`{here.get('lean_decl', '?')}`)." if isinstance(here, dict) else
                   f"Best proved in this repository: {here}.")
    elif not here and board.get("best_evidence") != "lean":
        out.append("Nothing on this board is proved in this repository yet; a first Lean proof "
                   "of any value is progress.")
    return out + [""]


def packet(data: dict, nid: str, root: pathlib.Path) -> str:
    node = next((n for n in data["nodes"] if n["id"] == nid), None)
    if node is None:
        raise SystemExit(f"no node {nid}")
    out = intro(data, nid, node["title"], node.get("kind", "prove"))
    if node.get("goal"):
        out += ["## Goal", "", node["goal"].strip(), ""]
    if node.get("statement"):
        out += ["## Lean statement to prove", "", "```lean", node["statement"].strip(), "```", ""]
    out += prior_lines(data, node.get("prior_work", []))
    if node.get("prior_work_checked"):
        out += [f"Prior-work search for this node: {node['prior_work_checked'].strip()}", ""]
    if node.get("hint"):
        out += ["## Hint (a suggestion, not checked; ignore it if it does not work)", "",
                node["hint"].strip(), ""]
    board = next((b for b in data["boards"] if b["id"] == node.get("board")), None)
    if board:
        out += [f"## Scoreboard {board['id']}", ""] + best_lines(data, board)
        out += attempt_lines(data, board["id"])
    if nid in data.get("claims", {}):
        c = data["claims"][nid]
        out += [f"Note: {c.get('by')} has claimed this task until {c.get('expires_at')}"
                f" ({c.get('note', '')}). Coordinate or pick another.", ""]
    decls = node.get("lean_decl", [])
    if decls:
        decls = [decls] if isinstance(decls, str) else decls
        out += ["## Main declarations", ""] + [f"- `{d}`" for d in decls] + [""]
    if node.get("result"):
        out += ["## Done so far", "", node["result"].strip(), ""]
    kind = node.get("kind", "prove")
    out += doc_mentions(nid, root)
    if kind == "scout":
        out += prior_index_lines(data)
        scouted = root / "frontier" / "SCOUTED.md"
        if scouted.exists():
            out += ["## Approaches already proposed (do not repeat; build on or refute them)", "",
                    scouted.read_text(encoding="utf-8").strip(), ""]
    budget = CHAT_CHAR_LIMIT if node.get("size") == "chat" else CONTEXT_CHAR_LIMIT
    out += context_lines(data, node_files(data, node), root, budget)
    if kind not in ("scout", "review"):
        out += rules_lines(data)
    out += ["## What to send back", ""] + SEND_BACK.get(kind, SEND_BACK["prove"])
    form = "Propose a direction" if kind == "scout" else "Submit work"
    form_note = (" (or, without GitHub, send it to whoever gave you this task)"
                 if kind == "scout" else "")
    out += ["3. One line: anything about this task or its instructions that slowed you down.", "",
            f"A person submits this with the project's `{form}` issue form{form_note}, naming "
            f"`{nid}`.", ""]
    return "\n".join(out)


SEND_BACK = {
    "prove": ["1. One complete Lean file, or the exact step where it fails and why.",
              "2. Two or three sentences on the approach."],
    "scout": ["1. A written proposal: the approach, the structural feature it uses, which barrier "
              "variants it survives, who has tried it, and two or three checkable first steps. "
              "Lean is optional. A well-argued no is also useful.",
              "2. A one-line verdict: worth a direction, or not."],
    "import": ["1. What you checked (build, axioms, the statement against ours) and the verdict: "
               "usable, usable with changes, or not, with reasons.",
               "2. If usable, the bridge theorem statement linking it to our definitions."],
    "review": ["1. One line per item checked: what the source says (with page or theorem number), "
               "or `could not check` and why. Do not fill gaps from memory.",
               "2. The corrections to make, if any."],
    "tooling": ["1. The script or change, with a `--self-test`.",
                "2. Two or three sentences on what it replaces."],
    "search": ["1. The search parameters and range covered, the result, and how to reproduce it.",
               "2. Any hit as a certificate the kernel can check."],
}


def board_packet(data: dict, bid: str, root: pathlib.Path) -> str:
    board = next((b for b in data["boards"] if b["id"] == bid), None)
    if board is None:
        raise SystemExit(f"no board {bid}")
    out = intro(data, bid, board["title"])
    if board.get("description"):
        out += [board["description"].strip(), ""]
    out += best_lines(data, board)
    if board.get("history"):
        out += ["Earlier values:", ""]
        for h in board["history"]:
            when = ", ".join(str(h[k]) for k in ("date", "by") if k in h)
            out.append(f"- {h['value']}{f' ({when})' if when else ''}: {evidence_text(data, h)}")
        out.append("")
    out += ["## Statement to beat", "",
            f"Prove this with a value {board['better']} than {board['best']}:", "",
            "```lean", board["statement"].strip(), "```", ""]
    out += prior_lines(data, [board["prior_work"]] if board.get("prior_work") else [])
    out += attempt_lines(data, bid)
    out += nogo_lines(root)
    out += context_lines(data, board.get("context", []), root)
    out += rules_lines(data)
    out += ["## What to send back", "",
            "1. One complete Lean file: either the statement above with a better value, or a "
            "proved limit: a `counterexample`, a `nogo` (the property your method uses also "
            "holds for a barrier variant where the conclusion is false), or a `ceiling` (your "
            "method at parameter k cannot beat value v). See `frontier/BARRIERS.md`.",
            "2. Two or three sentences on the approach and the value it reached.",
            "3. One line: anything about this task or its instructions that slowed you down.", "",
            f"A person submits this at the project's issue form `Submit work` with board `{bid}`. "
            "Proved limits are added to the attempts log by PR. A plain note on where an "
            "approach stopped stays in the issue and is not committed, unless the same route "
            "has failed three or more times.", ""]
    return "\n".join(out)


def self_test() -> int:
    with tempfile.TemporaryDirectory() as tmp:
        root = pathlib.Path(tmp)
        (root / "frontier").mkdir()
        (root / "Challenge.lean").write_text("def Conjecture : Prop := True\n", encoding="utf-8")
        (root / "problem.toml").write_text('[problem]\ntitle = "T"\nnamespace = "P"\n',
                                           encoding="utf-8")
        (root / "frontier" / "DIRECTIONS.toml").write_text(
            '[[direction]]\nid = "A"\nmode = "exploit"\nshare = 7\n'
            '[[direction]]\nid = "B"\nmode = "explore"\nshare = 3\n'
            '[[direction]]\nid = "C"\nmode = "exploit"\nshare = 50\nstatus = "retired"\n',
            encoding="utf-8")
        (root / "frontier" / "PRIOR_WORK.toml").write_text(
            '[[work]]\nid = "W1"\nurl = "https://example.org/w1"\nstatus = "UNCHECKED"\n'
            'claims = "lemma X"\n', encoding="utf-8")
        (root / "frontier" / "FRONTIER.toml").write_text(
            '[[node]]\nid = "N0"\nstatus = "PROVED"\ntitle = "base"\nneeds = []\n'
            '[[node]]\nid = "N1"\nstatus = "OPEN_SUBGOAL"\ntitle = "a"\nneeds = ["N0"]\n'
            'direction = "A"\nsize = "chat"\nstatement = "theorem t : 1 = 1"\ngoal = "g"\n'
            'prior_work = ["W1"]\nprior_work_checked = "x"\n'
            '[[node]]\nid = "N2"\nstatus = "OPEN_SUBGOAL"\ntitle = "b"\nneeds = []\n'
            'direction = "B"\nprior_work_checked = "x"\n'
            '[[node]]\nid = "N3"\nstatus = "OPEN_SUBGOAL"\ntitle = "blocked"\nneeds = ["N2"]\n'
            'direction = "A"\nprior_work_checked = "x"\n'
            '[[node]]\nid = "N5"\nstatus = "OPEN_SUBGOAL"\ntitle = "old"\nneeds = []\n'
            'direction = "C"\nprior_work_checked = "x"\n'
            '[[node]]\nid = "N6"\nstatus = "OPEN_SUBGOAL"\ntitle = "on board"\nneeds = []\n'
            'direction = "B"\nboard = "BD"\nprior_work_checked = "x"\npriority = -1\n',
            encoding="utf-8")
        (root / "P").mkdir()
        (root / "P" / "Nogo.lean").write_text("theorem nogo_sieve : True := trivial\n",
                                              encoding="utf-8")
        (root / "frontier" / "SCOREBOARDS.toml").write_text(
            '[[board]]\nid = "BD"\ntitle = "density"\ndirection = "A"\nbetter = "higher"\n'
            'statement = "theorem bd : c = 3/4"\nbest = "3/4"\nbest_evidence = "cited"\n'
            'prior_work = "W1"\nsize = "chat"\npriority = -1\n'
            '[[board.history]]\nvalue = "1/2"\nevidence = "lean"\nlean_decl = "P.nogo_sieve"\n'
            '[[board]]\nid = "OLD"\ntitle = "closed"\ndirection = "B"\nbetter = "lower"\n'
            'statement = "s"\nbest = "2"\nbest_evidence = "claimed"\nprior_work = "W1"\n'
            'status = "closed"\n', encoding="utf-8")
        (root / "frontier" / "attempts").mkdir()
        (root / "frontier" / "attempts" / "BD.toml").write_text(
            '[[attempt]]\napproach = "zeta"\nvalue_reached = "0.6"\nstopped_at = "plain note"\n'
            'evidence = "note"\ndate = "2026-01-01"\nby = "a"\n'
            '[[attempt]]\napproach = "sieve"\nstopped_at = "parity barrier"\n'
            'evidence = "nogo"\nlean_decl = "P.nogo_sieve"\ndate = "2026-01-02"\nby = "b"\n'
            '[[attempt]]\napproach = "zeta"\nstopped_at = "LP dual"\nevidence = "ceiling"\n'
            'lean_decl = "P.nogo_sieve"\ndate = "2026-01-03"\nby = "c"\n', encoding="utf-8")
        data = load(root)
        data["problem"]["lean_root"] = "P"
        errors, warnings = validate(data, root)
        bad = dict(data, nodes=data["nodes"] + [{"id": "N4", "status": "OPEN_SUBGOAL",
                                                  "title": "x", "needs": ["NOPE"]}])

        def broken(**changes) -> list[str]:
            board = dict(data["boards"][0], **changes)
            return validate(dict(data, boards=[board] + data["boards"][1:]), root)[0]

        bad_attempt = {"approach": "x", "stopped_at": "y", "evidence": "nogo", "date": "d",
                       "by": "z"}
        rng = random.Random(0)
        picks = [suggest(data, None, None, rng)["id"] for _ in range(1000)]
        text = packet(data, "N1", root)
        btext = board_packet(data, "BD", root)
        ntext = packet(data, "N6", root)
        long_lean = "theorem big : True := by\n" + "  trivial\n" * 3000 + "def small := 1\n"
        outline = lean_outline(long_lean)
        claimed = dict(data, claims={"N1": {"by": "x", "expires_at": "2999-01-01T00:00:00+00:00"}})
        cpicks = {suggest(claimed, None, None, random.Random(i))["id"] for i in range(200)}
        scout = dict(data, nodes=data["nodes"] + [{"id": "S1", "status": "OPEN_SUBGOAL",
                     "title": "s", "needs": [], "kind": "scout", "goal": "g"}])
        stext = packet(scout, "S1", root)
        chat_nogoal = dict(data, nodes=data["nodes"] + [{"id": "C1", "status": "OPEN_SUBGOAL",
                           "title": "c", "needs": [], "size": "chat"}])
        checks = [
            ("theorem big" in outline and "def small" in outline and len(outline) < 200,
             f"outline wrong: {outline[:200]!r}"),
            ("N1" not in cpicks, "next offered a claimed node"),
            ("written proposal" in stext and "One complete Lean file" not in stext,
             "scout packet asks for a Lean file"),
            ("## Rules" not in stext and "Propose a direction" in stext
             and "Known outside work" in stext, "scout packet has Lean rules or wrong form"),
            (validate(chat_nogoal, root)[0], "chat node without goal not an error"),
            (not errors and not [w for w in warnings if "lean_decl" in w],
             f"valid frontier flagged: {errors} {warnings}"),
            (validate(bad, root)[0], "unknown dependency not flagged"),
            (broken(direction="Z"), "board with unknown direction not flagged"),
            (broken(better="more"), "bad `better` not flagged"),
            (broken(best="lots"), "non-numeric best not flagged"),
            (broken(prior_work="NOPE"), "unknown prior work on board not flagged"),
            (broken(best_evidence="lean"), "lean best without lean_decl not flagged"),
            (validate(dict(data, attempts={"BD": [bad_attempt]}), root)[0],
             "nogo attempt without lean_decl not flagged"),
            (validate(dict(data, attempts={"BD": [dict(bad_attempt, evidence="maybe")]}),
                      root)[0], "unknown attempt evidence not flagged"),
            (validate(dict(data, attempts={"ZZ": [dict(bad_attempt, evidence="note")]}),
                      root)[0], "attempts file for unknown board not flagged"),
            (validate(dict(data, attempts={"BD": [dict(bad_attempt, lean_decl="P.gone")]}),
                      root)[1], "missing lean_decl not warned"),
            ("N3" not in picks, "picked a node whose dependency is open"),
            ("N5" not in picks, "picked a node in a retired direction"),
            ("OLD" not in picks, "picked a closed board"),
            (600 < picks.count("N1") < 800, f"exploit share off: {picks.count('N1')}/1000"),
            ("BD" not in picks, "board outranked a higher-priority node"),
            (suggest(data, "explore", None, rng)["id"] == "N2", "mode filter failed"),
            (suggest(dict(data, nodes=data["nodes"][:1]), None, "chat", rng)["id"] == "BD",
             "board not offered by next"),
            ("theorem t : 1 = 1" in text and "def Conjecture" in text
             and "https://example.org/w1" in text, "packet missing statement/context/prior work"),
            ("theorem bd : c = 3/4" in btext and "higher than 3/4" in btext
             and "https://example.org/w1" in btext, "board packet missing statement/best"),
            (btext.index("### `sieve`") < btext.index("### `zeta`")
             and btext.index("ceiling `P.nogo_sieve`") < btext.index("note, reached 0.6"),
             "attempts not ordered with proved limits first"),
            ("parity barrier" in ntext and "Current best: 3/4" in ntext,
             "node packet missing its board's attempts"),
        ]
    failed = [msg for ok, msg in checks if not ok]
    for msg in failed:
        print(f"FAIL: {msg}", file=sys.stderr)
    if not failed:
        print("PASS: frontier.py validate/next/packet/board self-test.")
    return 1 if failed else 0


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--self-test", action="store_true")
    sub = ap.add_subparsers(dest="cmd")
    sub.add_parser("validate")
    nx = sub.add_parser("next")
    nx.add_argument("--mode", choices=sorted(MODES))
    nx.add_argument("--size", choices=sorted(SIZES))
    nx.add_argument("--seed", type=int)
    nx.add_argument("--claim", metavar="NAME", help="claim the suggestion for NAME (shared file)")
    nx.add_argument("--kind", choices=sorted(KINDS), help="only nodes of this kind")
    ls = sub.add_parser("list")
    ls.add_argument("--all", action="store_true", help="include proved and blocked nodes")
    pk = sub.add_parser("packet")
    pk.add_argument("node")
    pk.add_argument("--claim", metavar="NAME", help="claim the node for NAME before printing")
    bd = sub.add_parser("board")
    bd.add_argument("board")
    args = ap.parse_args()
    if args.self_test:
        return self_test()
    data = load(REPO_ROOT)
    if args.cmd == "validate":
        errors, warnings = validate(data)
        for w in warnings:
            print(f"WARN: {w}")
        for e in errors:
            print(f"FAIL: {e}", file=sys.stderr)
        if not errors:
            print(f"PASS: {len(data['nodes'])} nodes, {len(data['directions'])} directions, "
                  f"{len(data['prior'])} prior-work entries, {len(data['boards'])} boards, "
                  f"{sum(map(len, data['attempts'].values()))} attempts.")
        return 1 if errors else 0
    if args.cmd == "list":
        print("(claim before reading a packet: `next --claim NAME` or `packet ID --claim NAME`)")
        ready = {n["id"] for n in open_nodes(data)}
        for n in data["nodes"] + [dict(b, board=b["id"]) for b in data["boards"]]:
            st = n.get("status", "active")
            if not args.all and st not in ("OPEN_SUBGOAL", "PARTIAL", "active"):
                continue
            mark = ("claimed:" + data["claims"][n["id"]].get("by", "?")
                    if n["id"] in data["claims"] else ("ready" if n["id"] in ready else "blocked"))
            print(f"{n['id']:14} {st:15} {n.get('kind', 'prove'):8} {n.get('size', 'repo'):7} "
                  f"{mark:16} {n['title'][:70]}")
        return 0
    if args.cmd == "next":
        if args.kind:
            data["nodes"] = [n for n in data["nodes"] if n.get("kind", "prove") == args.kind]
            data["boards"] = [] if args.kind != "prove" else data["boards"]
        rng = random.Random(args.seed)
        node = suggest(data, args.mode, args.size, rng)
        while node is not None and args.claim:
            msg = claims_mod.claim(node["id"], args.claim)
            if not msg.startswith("ALREADY"):
                print(msg)
                break
            data["claims"][node["id"]] = {"by": "other"}
            node = suggest(data, args.mode, args.size, rng)
        if node is None:
            print("No ready open node matches.")
            return 1
        if data["claims"]:
            print(f"({len(data['claims'])} nodes are claimed by others: "
                  "python3 scripts/claims.py list)")
        kind = "board" if "board" in node and node["board"] == node["id"] else "packet"
        print(f"{node['id']}  [{node.get('direction', '-')}, {node.get('size', 'repo')}]  "
              f"{node['title']}")
        print(f"Task prompt: python3 scripts/frontier.py {kind} {node['id']}")
        if not args.claim:
            print(f"Claim it first: python3 scripts/claims.py claim {node['id']} --by <name>"
                  " (or rerun with --claim <name>)")
        return 0
    if args.cmd == "packet":
        if args.claim:
            msg = claims_mod.claim(args.node, args.claim)
            print(msg, file=sys.stderr)
            if msg.startswith("ALREADY"):
                return 1
        print(packet(data, args.node, REPO_ROOT))
        return 0
    if args.cmd == "board":
        print(board_packet(data, args.board, REPO_ROOT))
        return 0
    ap.print_help()
    return 1


if __name__ == "__main__":
    sys.exit(main())
