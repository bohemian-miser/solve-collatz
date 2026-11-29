#!/usr/bin/env bash
# Problem-specific barrier red-team & search smoke checks run automatically by `.github/workflows/verify.yml`.
set -euo pipefail

if [ -f scripts/check_source_guards.py ]; then
  python3 scripts/check_source_guards.py
fi

if [ -f scripts/native_cache.py ]; then
  echo "=== Upstream Native Cache Self-Test ==="
  python3 scripts/native_cache.py --self-test
fi

if [ -f scripts/build_dashboard.py ]; then
  echo "=== Dashboard Builder Self-Test ==="
  python3 scripts/build_dashboard.py --self-test
fi

for tool in frontier vet_external friction claims check_file check_links gate; do
  if [ -f "scripts/$tool.py" ]; then
    python3 "scripts/$tool.py" --self-test
  fi
done

if [ -f scripts/frontier.py ]; then
  python3 scripts/frontier.py validate
fi

if [ -f search/example_engine/run_example_engine.py ]; then
  python3 search/example_engine/run_example_engine.py
fi

if [ -f search/verify_json_artifacts.py ]; then
  echo "=== Upstream JSON Artifact Verifier Self-Test & Logs ==="
  python3 search/verify_json_artifacts.py --self-test
  if [ -d search/logs ]; then
    python3 search/verify_json_artifacts.py search/logs
  fi
fi

echo "=== Collatz Barrier Red-Team Harness ==="
python3 search/barrier_redteam.py --verify-barriers
python3 search/barrier_redteam.py --check-stopping-bound "lambda n, k: k <= 100 * n.bit_length()" --limit 1000

echo "=== Track B Diophantine Cycle-Hunter Smoke Test ==="
python3 search/cycle_hunter.py --self-test --max-k 200

echo "=== Track B C11 Glide-Hunter Self-Test & Smoke Sweep ==="
python3 search/glide_hunter/run_glide_hunter.py --self-test --range-end 100000 --sieve-bits 20

echo "=== Track B C11 M-Circuit Hunter Self-Test (m=2..7, u128/u256/u512/u1024 + Mode 2 CF) ==="
python3 search/mcircuit_hunter/run_mcircuit_hunter.py --self-test --threads 4

echo "=== Range certificate generator: profiler vs Python model of rangeWalk ==="
python3 search/range_cert/gen_shells.py --self-test

echo "=== Rewriting-system termination certificates (RewritingCert, RewritingMatrixCert) ==="
python3 search/rewriting_cert.py --self-test

echo "=== Ratio chain for BarinaCycleBounds.lean: rounding, instances, file in sync ==="
python3 search/range_cert/ratio_chain.py --self-test
