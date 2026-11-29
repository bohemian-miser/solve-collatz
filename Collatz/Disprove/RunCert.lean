/-
Copyright (c) 2026 The solve-collatz contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Collatz.Disprove.FastCert

/-!
# Run-length orbit certificates (`DISPROVE-007`, part a)

`Collatz.Disprove.FastCert` advances a fixed `K` Terras steps per kernel loop round. Here one round
advances a whole run: `a` odd Terras steps followed by `b` even ones, for any `a` and `b`.

* A run of `a` odd steps needs `n ≡ -1 (mod 2^a)` and sends `n` to `oddRun a n =
  3^a * (n / 2^a + 1) - 1` (`terras_all_odd_rising`).
* A run of `b` even steps needs `2^b ∣ n` and sends `n` to `n / 2^b` (`terrasIter_two_pow_mul`).
* `runsCheck rs n m` walks the list `rs` of pairs `(a, b)` from `n`, tests both congruences in
  every round and tests that the walk ends at `m`. `terrasIter_of_runsCheck` turns `= true` into
  `terrasIter (runsLen rs) n = m`, and `collatzDisproof_of_runsCheck` closes a cycle.
  Segments glue with `terrasIter_trans_eq`, as in `FastCert`.

The runs do not have to be maximal, so every orbit has a run list, but the format only pays off
when runs are long: an `m`-circuit is `m` rounds, whatever its length. Measured (CPU time, one
core, proof by `decide +kernel`): the single run of `100000` odd steps from `2^100000 - 1` takes
under `0.1 s` here and `1.1 s` with `FastCert` blocks of `8`. The orbit of `2^2000 - 1` to `1`
(`17574` Terras steps, `3887` runs) takes `1.5 s` here and under `0.2 s` with `FastCert`, so for
orbits with typical parities use `FastCert`. `search/cycle_hunter.py` (`emit_lean_cert_runs`)
writes certificates in this form.

Not done here (still open in `DISPROVE-007`): applying a repeated block of rounds `r` times in
`O(log r)` kernel steps. That could only help with orbit segments: a cycle whose vector is a
repeated block is the cycle of the block (`vecCycleCheck_of_repeatVec` in
`Collatz.Disprove.VecCert`).
-/

@[expose] public section

namespace SolveCollatz.Disprove

/-! ### 1. One run of even steps, one run of odd steps -/

/-- `b` Terras steps from `2^b * q` are `b` halvings. -/
theorem terrasIter_two_pow_mul (b q : Nat) : terrasIter b (2 ^ b * q) = q := by
  induction b with
  | zero =>
    show 2 ^ 0 * q = q
    rw [Nat.pow_zero, Nat.one_mul]
  | succ b ih =>
    have hsplit : 2 ^ (b + 1) * q = 2 * (2 ^ b * q) := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ b) 2, Nat.mul_assoc]
    show terrasIter b (terrasStep (2 ^ (b + 1) * q)) = q
    rw [hsplit, terrasStep_even (Nat.mul_mod_right 2 _), Nat.mul_div_cancel_left _ (by decide), ih]

/-- If `2^b` divides `n`, then `b` Terras steps from `n` give `n / 2^b`. -/
theorem terrasIter_of_mod_two_pow_eq_zero {b n : Nat} (h : n % 2 ^ b = 0) :
    terrasIter b n = n / 2 ^ b := by
  have hn : 2 ^ b * (n / 2 ^ b) = n := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h)
  have hrun := terrasIter_two_pow_mul b (n / 2 ^ b)
  rwa [hn] at hrun

/-- Value after a run of `a` odd Terras steps from `n ≡ -1 (mod 2^a)`. -/
def oddRun (a n : Nat) : Nat :=
  Nat.sub (Nat.mul (Nat.pow 3 a) (Nat.add (Nat.div n (Nat.pow 2 a)) 1)) 1

/-- If `n ≡ -1 (mod 2^a)`, then `a` Terras steps from `n` give `oddRun a n`. -/
theorem terrasIter_of_mod_two_pow_eq_pred {a n : Nat} (h : n % 2 ^ a = 2 ^ a - 1) :
    terrasIter a n = oddRun a n := by
  cases a with
  | zero =>
    show n = 3 ^ 0 * (n / 2 ^ 0 + 1) - 1
    rw [Nat.div_one, Nat.one_mul, Nat.add_sub_cancel]
  | succ a => exact (terras_all_odd_rising (Nat.succ_pos a) h).2.1

/-! ### 2. Walking a list of runs -/

/-- Number of Terras steps in a list of runs `(a, b)`: the sum of all `a + b`. -/
def runsLen : List (Nat × Nat) → Nat
  | [] => 0
  | r :: rs => r.1 + r.2 + runsLen rs

/-- After the odd run reached `c`: test `2^b ∣ c` and hand `c / 2^b` to the rest of the walk. -/
def evenRunThen (b c : Nat) (rest : Nat → Bool) : Bool :=
  and (Nat.beq (Nat.mod c (Nat.pow 2 b)) 0) (rest (Nat.div c (Nat.pow 2 b)))

/-- Walk the runs `rs` from `n`: each `(a, b)` needs `n ≡ -1 (mod 2^a)`, moves to `oddRun a n`,
needs `2^b` to divide that, and moves to the quotient. The walk must end at `m`. -/
def runsCheck : List (Nat × Nat) → Nat → Nat → Bool
  | [], n, m => Nat.beq n m
  | r :: rs, n, m =>
    and (Nat.beq (Nat.mod n (Nat.pow 2 r.1)) (Nat.sub (Nat.pow 2 r.1) 1))
      (evenRunThen r.2 (oddRun r.1 n) (fun c => runsCheck rs c m))

/-- Soundness of `runsCheck`: the Terras orbit of `n` is at `m` after `runsLen rs` steps. -/
theorem terrasIter_of_runsCheck {rs : List (Nat × Nat)} {n m : Nat}
    (h : runsCheck rs n m = true) : terrasIter (runsLen rs) n = m := by
  induction rs generalizing n with
  | nil => exact Nat.beq_eq.mp h
  | cons r rs ih =>
    have h' : (Nat.beq (n % 2 ^ r.1) (2 ^ r.1 - 1) &&
        (Nat.beq (oddRun r.1 n % 2 ^ r.2) 0 &&
          runsCheck rs (oddRun r.1 n / 2 ^ r.2) m)) = true := h
    simp only [Bool.and_eq_true, Nat.beq_eq] at h'
    show terrasIter (r.1 + r.2 + runsLen rs) n = m
    rw [← terrasIter_add, ← terrasIter_add, terrasIter_of_mod_two_pow_eq_pred h'.1,
      terrasIter_of_mod_two_pow_eq_zero h'.2.1]
    exact ih h'.2.2

/-- `runsCheck` with the step count written as one number, for gluing segments with
`terrasIter_trans_eq`. -/
theorem terrasIter_of_runsCheck_eq {rs : List (Nat × Nat)} {n m t : Nat}
    (h : runsCheck rs n m = true) (ht : runsLen rs = t) : terrasIter t n = m :=
  ht ▸ terrasIter_of_runsCheck h

/-- Cycle check: `4 < n`, at least one step, and the walk returns to `n`. -/
def runsCycleCheck (rs : List (Nat × Nat)) (n : Nat) : Bool :=
  and (Nat.blt 4 n) (and (Nat.blt 0 (runsLen rs)) (runsCheck rs n n))

/-- **Run-length Track B certificate:** a passing `runsCycleCheck` proves `CollatzDisproof`. -/
theorem collatzDisproof_of_runsCycleCheck {rs : List (Nat × Nat)} {n : Nat}
    (h : runsCycleCheck rs n = true) : CollatzDisproof := by
  have h' : (Nat.blt 4 n && (Nat.blt 0 (runsLen rs) && runsCheck rs n n)) = true := h
  simp only [Bool.and_eq_true, Nat.blt_eq] at h'
  exact collatzDisproof_of_terrasCycle h'.1 h'.2.1 (terrasIter_of_runsCheck h'.2.2)

/-! ### 3. Smoke tests -/

/-- `27 → 1` in `70` Terras steps, as `17` runs. -/
example : runsCheck [(2, 1), (5, 1), (1, 1), (2, 1), (3, 1), (4, 1), (1, 2), (3, 1), (2, 1),
    (6, 2), (4, 3), (1, 1), (1, 1), (1, 3), (1, 2), (3, 4), (1, 3)] 27 1 = true := by
  decide +kernel

/-- One round for `2^200 - 1`: `200` odd steps, then `3^200 - 1` is divisible by `2^5`. -/
example : runsCheck [(200, 5)] (2 ^ 200 - 1) ((3 ^ 200 - 1) / 2 ^ 5) = true := by decide +kernel

/-- A wrong run is caught: `27` is `3` modulo `8`, so it does not start `3` odd steps. -/
example : runsCheck [(3, 0)] 27 242 = false := by decide +kernel

/-- The orbit of `27` is not a cycle. -/
example : runsCycleCheck [(2, 1), (5, 1)] 27 = false := by decide +kernel

end SolveCollatz.Disprove

end
