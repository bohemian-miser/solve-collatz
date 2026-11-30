/-
Copyright (c) 2026 The solve-collatz contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CycleLenPoly59
import Collatz.Prove.Diophantine.PolyGapBound

/-!
# `DIOPH-003` Bridge: `mmusson/collatz` `gap_all59` → Unconditional 1- & 2-Circuit Exclusion

This isolated Mathlib sub-package imports both:
* `CycleLenPoly59` from `mmusson/collatz` (`f4f7e3d`, `IrrationalityMeasureLog23` library), which
  proves `Collatz.gap_all59 : ∀ {k L : ℕ}, 0 < k → 3 ^ k < 2 ^ L → 2 ^ L ≤ 2 ^ 172 * k ^ 58 * (2 ^ L - 3 ^ k)`;
* `Collatz.Prove.Diophantine.PolyGapBound` from the pure-core `solve-collatz` library, which proves
  that `SolveCollatz.PolyGapBound 172 58` rules out all non-trivial Steiner 1-circuits and Simons
  2-circuits.

Combining them in a single Lean 4.34.0-rc2 kernel discharges `DIOPH-003` unconditionally with
standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace SolveCollatz.Bridge

/-- **`DIOPH-003` (`LIB-MMUSSON` statement match):** `mmusson/collatz`'s `Collatz.gap_all59`
discharges `SolveCollatz.PolyGapBound 172 58` definitionally. -/
theorem bridge_polyGapBound_172_58 : SolveCollatz.PolyGapBound 172 58 :=
  fun _k _L hk h3 => Collatz.gap_all59 hk h3

/-- **Unconditional Steiner 1-circuit non-existence (zero hypotheses):**
there is no non-trivial positive 1-circuit Collatz cycle. -/
theorem bridge_no_nontrivial_oneCircuit :
    ∀ n m e : Nat, 1 < n → ¬ SolveCollatz.IsOneCircuitCycle n m e :=
  (SolveCollatz.no_nontrivial_one_two_circuit_of_polyGapBound_172_58 bridge_polyGapBound_172_58).1

/-- Existential negation form of `bridge_no_nontrivial_oneCircuit`. -/
theorem bridge_not_exists_oneCircuit :
    ¬ ∃ n m e : Nat, 1 < n ∧ SolveCollatz.IsOneCircuitCycle n m e := by
  rintro ⟨n, m, e, hn, hcyc⟩
  exact bridge_no_nontrivial_oneCircuit n m e hn hcyc

/-- **Unconditional Simons 2-circuit non-existence (zero hypotheses):**
there is no non-trivial positive 2-circuit Collatz cycle. -/
theorem bridge_no_nontrivial_twoCircuit :
    ∀ n k₁ e₁ k₂ e₂ : Nat, ¬ SolveCollatz.IsTwoCircuitCycle n k₁ e₁ k₂ e₂ :=
  (SolveCollatz.no_nontrivial_one_two_circuit_of_polyGapBound_172_58 bridge_polyGapBound_172_58).2

/-- Existential negation form of `bridge_no_nontrivial_twoCircuit`. -/
theorem bridge_not_exists_twoCircuit :
    ¬ ∃ n k₁ e₁ k₂ e₂ : Nat, SolveCollatz.IsTwoCircuitCycle n k₁ e₁ k₂ e₂ := by
  rintro ⟨n, k₁, e₁, k₂, e₂, hcyc⟩
  exact bridge_no_nontrivial_twoCircuit n k₁ e₁ k₂ e₂ hcyc

/-- Combined unconditional non-existence of non-trivial 1- and 2-circuit Collatz cycles. -/
theorem bridge_no_nontrivial_one_or_two_circuit :
    (∀ n m e : Nat, 1 < n → ¬ SolveCollatz.IsOneCircuitCycle n m e) ∧
      (∀ n k₁ e₁ k₂ e₂ : Nat, ¬ SolveCollatz.IsTwoCircuitCycle n k₁ e₁ k₂ e₂) :=
  ⟨bridge_no_nontrivial_oneCircuit, bridge_no_nontrivial_twoCircuit⟩

end SolveCollatz.Bridge
