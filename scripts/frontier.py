#!/usr/bin/env python3
"""Pick work from the frontier and turn a node into a prompt any chatbot can work from.

Reads `frontier/FRONTIER.toml`, `frontier/DIRECTIONS.toml` and `frontier/PRIOR_WORK.toml`.

  validate        check node fields, directions and prior-work links; exit 1 on errors
  next            suggest one open node, sampling directions by their `share` (explore vs exploit)
  packet NODE     print a self-contained task prompt for NODE: goal, Lean statement, the context
                  files inlined, the rules, and what to send back. Paste it into any chat model.

Usage:
  python3 scripts/frontier.py validate
  python3 scripts/frontier.py next [--mode explore|exploit] [--size chat] [--seed N]
  python3 scripts/frontier.py packet KNOWN-001 > task.md
  python3 scripts/frontier.py --self-test
"""

from __future__ import annotations

import argparse
import pathlib
import random
import sys
import tempfile
import tomllib

REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent
STATUSES = {"PROVED", "OPEN_SUBGOAL", "IN_PROGRESS", "REFUTED", "BARRIER_BLOCKED"}
KINDS = {"prove", "import", "scout", "tooling", "search"}
SIZES = {"chat", "repo", "compute"}
MODES = {"exploit", "explore"}
CONTEXT_CHAR_LIMIT = 12000


def load(root: pathlib.Path) -> dict:
    def read(name: str) -> dict:
        p = root / "frontier" / name
        return tomllib.loads(p.read_text(encoding="utf-8")) if p.exists() else {}

    cfg_path = root / "problem.toml"
    return {
        "problem": tomllib.loads(cfg_path.read_text(encoding="utf-8")).get("problem", {})
        if cfg_path.exists() else {},
        "nodes": read("FRONTIER.toml").get("node", []),
        "directions": read("DIRECTIONS.toml").get("direction", []),
        "prior": read("PRIOR_WORK.toml").get("work", []),
    }


def validate(data: dict) -> tuple[list[str], list[str]]:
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
    return errors, warnings


def open_nodes(data: dict) -> list[dict]:
    done = {n["id"] for n in data["nodes"] if n.get("status") == "PROVED"}
    return [n for n in data["nodes"] if n.get("status") == "OPEN_SUBGOAL"
            and all(dep in done for dep in n.get("needs", []))]


def suggest(data: dict, mode: str | None, size: str | None, rng: random.Random) -> dict | None:
    """Pick a direction with probability proportional to `share`, then a ready node in it.

    Directions marked `explore` keep getting work even when an `exploit` direction is ahead,
    so new approaches are tried. Nodes without a direction go in a pool weighted like the
    smallest direction share."""
    ready = [n for n in open_nodes(data) if size is None or n.get("size", "repo") == size]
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


def packet(data: dict, nid: str, root: pathlib.Path) -> str:
    node = next((n for n in data["nodes"] if n["id"] == nid), None)
    if node is None:
        raise SystemExit(f"no node {nid}")
    prob = data["problem"]
    prior = {w["id"]: w for w in data["prior"]}
    out = [f"# Task {nid}: {node['title']}", ""]
    out += [f"You are helping a public Lean 4 project ({prob.get('title', 'an open problem')}). "
            "Everything you need is in this message; you do not need repository access.", ""]
    if node.get("goal"):
        out += ["## Goal", "", node["goal"].strip(), ""]
    if node.get("statement"):
        out += ["## Lean statement to prove", "", "```lean", node["statement"].strip(), "```", ""]
    if node.get("prior_work"):
        out += ["## Existing work to use, not redo", ""]
        out += [f"- {prior[r]['url']}: {prior[r]['claims']} (status: {prior[r]['status']})"
                for r in node["prior_work"]]
        out.append("")
    challenge = root / prob.get("challenge_file", "Challenge.lean")
    files = ([challenge.relative_to(root).as_posix()] if challenge.exists() else [])
    files += [p for p in node.get("context", []) if p not in files]
    if files:
        out += ["## Context files", ""]
    budget = CONTEXT_CHAR_LIMIT
    for rel in files:
        text = (root / rel).read_text(encoding="utf-8")
        if len(text) > budget:
            text = text[:budget] + "\n-- (truncated)"
        budget = max(0, budget - len(text))
        out += [f"### `{rel}`", "", "```lean" if rel.endswith(".lean") else "```", text.rstrip(),
                "```", ""]
    out += ["## Rules", "",
            f"- Lean 4, toolchain in `lean-toolchain`. Put declarations in namespace "
            f"`{prob.get('namespace', 'Problem')}`.",
            "- No `sorry`, `admit`, `native_decide`, `set_option` or new axioms.",
            "- Proofs at most 50 lines, lines at most 100 characters, a `/-- -/` docstring on "
            "every public declaration.",
            "- If you cannot finish, say exactly which step fails and why. A precise dead end is "
            "useful; a confident wrong proof is not.", "",
            "## What to send back", "",
            "1. One complete Lean file.",
            "2. Two or three sentences on the approach.",
            "3. One line: anything about this task or its instructions that slowed you down.", "",
            f"A person submits this at the project's issue form `Submit work` with node `{nid}`.", ""]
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
            'direction = "A"\nsize = "chat"\nstatement = "theorem t : 1 = 1"\n'
            'prior_work = ["W1"]\nprior_work_checked = "x"\n'
            '[[node]]\nid = "N2"\nstatus = "OPEN_SUBGOAL"\ntitle = "b"\nneeds = []\n'
            'direction = "B"\nprior_work_checked = "x"\n'
            '[[node]]\nid = "N3"\nstatus = "OPEN_SUBGOAL"\ntitle = "blocked"\nneeds = ["N2"]\n'
            'direction = "A"\nprior_work_checked = "x"\n'
            '[[node]]\nid = "N5"\nstatus = "OPEN_SUBGOAL"\ntitle = "old"\nneeds = []\n'
            'direction = "C"\nprior_work_checked = "x"\n', encoding="utf-8")
        data = load(root)
        errors, _ = validate(data)
        bad = dict(data, nodes=data["nodes"] + [{"id": "N4", "status": "OPEN_SUBGOAL",
                                                  "title": "x", "needs": ["NOPE"]}])
        rng = random.Random(0)
        picks = [suggest(data, None, None, rng)["id"] for _ in range(1000)]
        text = packet(data, "N1", root)
        checks = [
            (not errors, f"valid frontier flagged: {errors}"),
            (validate(bad)[0], "unknown dependency not flagged"),
            ("N3" not in picks, "picked a node whose dependency is open"),
            ("N5" not in picks, "picked a node in a retired direction"),
            (600 < picks.count("N1") < 800, f"exploit share off: {picks.count('N1')}/1000"),
            (suggest(data, "explore", None, rng)["id"] == "N2", "mode filter failed"),
            (suggest(data, None, "chat", rng)["id"] == "N1", "size filter failed"),
            ("theorem t : 1 = 1" in text and "def Conjecture" in text
             and "https://example.org/w1" in text, "packet missing statement/context/prior work"),
        ]
    failed = [msg for ok, msg in checks if not ok]
    for msg in failed:
        print(f"FAIL: {msg}", file=sys.stderr)
    if not failed:
        print("PASS: frontier.py validate/next/packet self-test.")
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
    pk = sub.add_parser("packet")
    pk.add_argument("node")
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
                  f"{len(data['prior'])} prior-work entries.")
        return 1 if errors else 0
    if args.cmd == "next":
        node = suggest(data, args.mode, args.size, random.Random(args.seed))
        if node is None:
            print("No ready open node matches.")
            return 1
        print(f"{node['id']}  [{node.get('direction', '-')}, {node.get('size', 'repo')}]  "
              f"{node['title']}")
        print(f"Claim it: comment `/claim {node['id']}` on the Frontier Claims issue.")
        return 0
    if args.cmd == "packet":
        print(packet(data, args.node, REPO_ROOT))
        return 0
    ap.print_help()
    return 1


if __name__ == "__main__":
    sys.exit(main())
