/-
Copyright (c) 2026 The solve-collatz contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Challenge

/-!
# Bridge to the `google-deepmind/formal-conjectures` statement (`STRUCT-001`)

`google-deepmind/formal-conjectures` (commit `7efc6d1`, file
`FormalConjectures/Wikipedia/CollatzConjecture.lean`, Apache-2.0) states the conjecture as

* `collatzStep n = if Even n then n / 2 else 3 * n + 1`,
* `collatz_conjecture (n : ℕ) (hn : n > 0) : ∃ m, collatzStep^[m] n = 1`.

`ErdosProblems/1135.lean` in the same repository restates this theorem by `type_of%`, so it is
the same statement. Both use Mathlib (`Even`, `Nat.iterate`), which this library does not depend
on. This file copies the two Mathlib definitions word for word (`NatEven`, `natIterate`) and
proves the copied statement equivalent to `CollatzConjecture`
(`collatzConjecture_iff_formalConjectures`).

For a project that has Mathlib, `collatzConjecture_iff_of_iterate` is the bridge to use: it
takes any step map that agrees with `collatzStep` and any iteration with the two defining
equations of `Nat.iterate`. With Mathlib, the hypotheses are discharged by `Nat.even_iff`,
`Function.iterate_zero_apply` and `Function.iterate_succ_apply`.
-/

@[expose] public section

namespace SolveCollatz.Statements

/-- Mathlib's `Even` on `ℕ`, copied: `n` is even if `n = r + r` for some `r`. -/
def NatEven (n : Nat) : Prop := ∃ r, n = r + r

/-- A natural number is `NatEven` exactly when it is `0` mod `2`. -/
theorem natEven_iff (n : Nat) : NatEven n ↔ n % 2 = 0 := by
  constructor
  · rintro ⟨r, rfl⟩
    omega
  · intro h
    exact ⟨n / 2, by omega⟩

/-- `NatEven` is decidable through `natEven_iff`. -/
instance : DecidablePred NatEven := fun n => decidable_of_iff _ (natEven_iff n).symm

/-- Mathlib's `Nat.iterate` on `ℕ → ℕ`, copied: `natIterate f k a` applies `f` to `a`
`k` times, peeling the first application off the front. -/
def natIterate (f : Nat → Nat) : Nat → Nat → Nat
  | 0, a => a
  | k + 1, a => natIterate f k (f a)

/-- The step map of `formal-conjectures`: halve if even, else `3n + 1`. The decidability
instance is a parameter, so this covers whatever instance the outside project uses. -/
def fcCollatzStep (inst : DecidablePred NatEven) (n : Nat) : Nat :=
  @ite _ (NatEven n) (inst n) (n / 2) (3 * n + 1)

/-- The `formal-conjectures` statement of the Collatz conjecture, on the copied definitions. -/
def FormalConjecturesCollatz (inst : DecidablePred NatEven) : Prop :=
  ∀ n : Nat, n > 0 → ∃ m, natIterate (fcCollatzStep inst) m n = 1

/-- The `formal-conjectures` step map is `collatzStep` from `Challenge.lean`, for every
decidability instance. -/
theorem fcCollatzStep_eq (inst : DecidablePred NatEven) (n : Nat) :
    fcCollatzStep inst n = collatzStep n := by
  unfold fcCollatzStep collatzStep
  by_cases h : n % 2 = 0
  · simp [natEven_iff, h]
  · simp [natEven_iff, h]

/-- Any `iter` with the defining equations of `Nat.iterate` for a map agreeing with
`collatzStep` is `collatzIter`. -/
theorem iter_eq_collatzIter (step : Nat → Nat) (iter : Nat → Nat → Nat)
    (hstep : ∀ n, step n = collatzStep n) (h0 : ∀ n, iter 0 n = n)
    (hs : ∀ k n, iter (k + 1) n = iter k (step n)) (m n : Nat) :
    iter m n = collatzIter m n := by
  induction m generalizing n with
  | zero => rw [h0]; rfl
  | succ k ih => rw [hs, ih, hstep]; rfl

/-- **Generic bridge.** If `step` agrees with `collatzStep` and `iter` satisfies
`iter 0 n = n` and `iter (k + 1) n = iter k (step n)`, then the conjecture stated with `iter`
is equivalent to `CollatzConjecture`. -/
theorem collatzConjecture_iff_of_iterate (step : Nat → Nat) (iter : Nat → Nat → Nat)
    (hstep : ∀ n, step n = collatzStep n) (h0 : ∀ n, iter 0 n = n)
    (hs : ∀ k n, iter (k + 1) n = iter k (step n)) :
    CollatzConjecture ↔ ∀ n : Nat, n > 0 → ∃ m, iter m n = 1 := by
  have h := iter_eq_collatzIter step iter hstep h0 hs
  constructor
  · intro hc n hn
    rcases hc n hn with ⟨m, hm⟩
    exact ⟨m, by rw [h]; exact hm⟩
  · intro hc n hn
    rcases hc n hn with ⟨m, hm⟩
    exact ⟨m, by rw [← h]; exact hm⟩

/-- **`STRUCT-001`.** `CollatzConjecture` from `Challenge.lean` is equivalent to the
`formal-conjectures` statement, for every decidability instance on `NatEven`. -/
theorem collatzConjecture_iff_formalConjectures (inst : DecidablePred NatEven) :
    CollatzConjecture ↔ FormalConjecturesCollatz inst :=
  collatzConjecture_iff_of_iterate (fcCollatzStep inst) (natIterate (fcCollatzStep inst))
    (fcCollatzStep_eq inst) (fun _ => rfl) (fun _ _ => rfl)

/-- The disproof direction: `CollatzDisproof` is exactly the negation of the
`formal-conjectures` statement. -/
theorem collatzDisproof_iff_not_formalConjectures (inst : DecidablePred NatEven) :
    CollatzDisproof ↔ ¬ FormalConjecturesCollatz inst :=
  not_congr (collatzConjecture_iff_formalConjectures inst)

end SolveCollatz.Statements
