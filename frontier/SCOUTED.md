# Approaches already proposed

One line per approach a scout task proposed, with the verdict and where the argument is. Scout
packets include this file so the next scout builds on these instead of repeating them.

| Approach | Verdict | Where |
|---|---|---|
| Wirsching's backward (predecessor) tree mod 3^k | no: density-type, cannot exclude a cycle; 2 is also a primitive root mod 5^k so it does not separate 3n+1 from 5n+1 | blind round 1, SCOUT-001 |
| Weak 3x+1 conjecture (Applegate-Lagarias semigroup) | no: semigroup membership also holds for 5 under 3n-1 and 13, 7 under 5n+1 (explicit certificates) | blind round 2, SCOUT-001 |
| The 3x+d family (rational cycles; Lagarias 1990, Belaga-Mignotte 1998) | no as a direction; note that barriers 1 and 3 are conjugate by n -> -n | blind round 4, SCOUT-001 |
| Berg-Meinardus functional equation (invariant functions, transfer operator) | no: invariant functions are arbitrary on Collatz components, so the equation restates the conjecture; Opfer 2011 claim withdrawn | blind round 5, SCOUT-001 |
| Residue-sieve limits (record lows mod 32, classes that never drop) | no as a direction; yes as one-PR lemmas: SIEVE-001, SIEVE-002 (the -1 class is already lt_terrasIter_two_pow_mul_sub_one) | blind round 5, SCOUT-002 |
