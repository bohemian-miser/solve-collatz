# Kernel limits for proofs by evaluation

Contributors kept rediscovering these, so they are collected here. They were measured on the
toolchain in `lean-toolchain`; treat them as rough sizes, since they move with the toolchain and the
machine. `set_option` is banned in this repo, so `maxRecDepth` and `exponentiation.threshold` cannot
be raised; work around them instead.

| Proof | Fails at about | Error | What to do instead |
|---|---|---|---|
| `decide` on a `collatzIter` equation | 111 Collatz steps | maximum recursion depth (`maxRecDepth`) | `decide +kernel` |
| `decide +kernel` on `collatzIter` | 4,000 to 10,000 Collatz steps | deep recursion in the kernel | blocks of Terras steps (`Collatz.Disprove.FastCert`) |
| one `decide +kernel` over a very long orbit, even in blocks | depends on memory | out of memory: the kernel keeps intermediate values | split into one declaration per segment (`terrasIter_trans_eq`) |
| `avoidsOneLoop` (`Collatz.Disprove.Cert`) | 400,000 steps | out of memory | `collatzIter_ne_one_of_cycle`: a cycle through `n > 4` never visits 1 |
| `decide +kernel` producing a number above about `2^24` bits (`3 ^ 10^7`, `4 ^ 10^7`) | about 16 million bits | the kernel refused to evaluate `Nat.pow` (maximum numeral size) | keep each segment's numbers smaller and glue segments (`terrasIter_trans_eq`) |
| `decide` on `a ^ e` with a large `e` | `e` above `exponentiation.threshold` | the power is not evaluated | `fastPow` and `fastPow_eq` (`CycleLengthBounds.lean`; see `cf_witness_two_pow_28`) |

Speed, in kernel time:

* stepping `collatzIter` one step at a time costs about 0.1 ms per step;
* `FastCert` with blocks of `K = 8` Terras steps checked the 134,404 Collatz steps of the orbit of
  `2^10000 - 1` in 0.9 s, about 7 µs per step;
* the range checker (`search/range_cert/gen_shells.py`) costs about 0.7 ms per sieve survivor.

What this means for a disproof: with Barina's range, a non-trivial cycle has at least
186,265,759,595 Collatz steps (`collatzCycle_length_ge_of_barina`). Checking one at the `FastCert`
rate would take about two weeks of kernel time, and at 0.1 ms per step about seven months.
For inequalities between huge powers, `BarinaCycleBounds.lean` shows how to avoid evaluating any
power above `2 ^ 50508` (bounds on `2 ^ p / 3 ^ q` carried along the continued fraction).

## Module boundaries

Under the module system a `def` is opaque to other modules unless its section is
`@[expose] public section` (or the def is `@[expose]`). A proof that unfolds a definition from
another file (`intro` through a `Prop`-valued def, `decide` on a def) works when both are in one
file and fails across files. `check_file.py X --with Y` checks the two as one file, so it does not
catch this; expose definitions that other files need to unfold.
