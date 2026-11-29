/-
Copyright (c) 2026 The solve-collatz contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Collatz.Known.RewritingCert

/-!
# Two-dimensional matrix termination certificates for the rewriting system

`RewritingCert.lean` checks affine interpretations `x ↦ a x + b` on `Nat`. This file
(`STRUCT-005A`) checks the next shape up, the matrix interpretations of Endrullis, Waldmann
and Zantema (J. Automated Reasoning 40, 2008) in dimension two: each letter acts on pairs of
natural numbers by `v ↦ M v + c` with a `2 × 2` matrix `M` of natural numbers.

* `srsTerminates_of_lin2Check`: if every letter has `M₁₁ ≥ 1`, and on every rule the matrix
  and vector of the right side are at most those of the left side entrywise, with the first
  vector entry strictly smaller, then the rules terminate on all strings. The first
  coordinate of the value read from `(0, 0)` drops at every step.
* `srsTerminates_yahDrop_f1`: the system without the rule `f1 → 0t` terminates, by the
  interpretation `dropF1Interp`. It was found for this file by a z3 search over matrices with
  entries at most `3`; it is not copied from the paper.

The same search (dimension two, entries at most `3`) finds none for the other nine open
weakened systems.
-/

@[expose] public section

namespace SolveCollatz

namespace Rewriting

/-- The map `(x, y) ↦ (m11 x + m12 y + c1, m21 x + m22 y + c2)` on pairs of natural
numbers. -/
structure Lin2 where
  /-- Row one, column one of the matrix. -/
  m11 : Nat
  /-- Row one, column two of the matrix. -/
  m12 : Nat
  /-- Row two, column one of the matrix. -/
  m21 : Nat
  /-- Row two, column two of the matrix. -/
  m22 : Nat
  /-- First entry of the constant vector. -/
  c1 : Nat
  /-- Second entry of the constant vector. -/
  c2 : Nat

/-- The value of the map `p` at the pair `v`. -/
def Lin2.eval (p : Lin2) (v : Nat × Nat) : Nat × Nat :=
  (p.m11 * v.1 + p.m12 * v.2 + p.c1, p.m21 * v.1 + p.m22 * v.2 + p.c2)

/-- The map `p` followed by `q`: `v ↦ q (p v)`. -/
def Lin2.andThen (p q : Lin2) : Lin2 where
  m11 := q.m11 * p.m11 + q.m12 * p.m21
  m12 := q.m11 * p.m12 + q.m12 * p.m22
  m21 := q.m21 * p.m11 + q.m22 * p.m21
  m22 := q.m21 * p.m12 + q.m22 * p.m22
  c1 := q.m11 * p.c1 + q.m12 * p.c2 + q.c1
  c2 := q.m21 * p.c1 + q.m22 * p.c2 + q.c2

/-- `p.andThen q` evaluates `p`, then `q`. -/
theorem Lin2.eval_andThen (p q : Lin2) (v : Nat × Nat) :
    (p.andThen q).eval v = q.eval (p.eval v) := by
  simp only [Lin2.andThen, Lin2.eval, Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Prod.mk.injEq]
  constructor <;> omega

/-- The map of a string, applying the maps of its letters from left to right. -/
def wordLin (I : Letter → Lin2) : List Letter → Lin2
  | [] => ⟨1, 0, 0, 1, 0, 0⟩
  | s :: w => (I s).andThen (wordLin I w)

/-- The value of the string `w` read from left to right from `v`, each letter applying its
map. -/
def run2 (I : Letter → Lin2) (v : Nat × Nat) : List Letter → Nat × Nat
  | [] => v
  | s :: w => run2 I ((I s).eval v) w

/-- Reading `u ++ w` reads `u`, then `w`. -/
theorem run2_append (I : Letter → Lin2) (v : Nat × Nat) (u w : List Letter) :
    run2 I v (u ++ w) = run2 I (run2 I v u) w := by
  induction u generalizing v with
  | nil => rfl
  | cons s u ih => exact ih _

/-- Reading `w` from `v` is evaluating its map at `v`. -/
theorem run2_eq_eval (I : Letter → Lin2) (v : Nat × Nat) (w : List Letter) :
    run2 I v w = (wordLin I w).eval v := by
  induction w generalizing v with
  | nil => simp [run2, wordLin, Lin2.eval]
  | cons s w ih => rw [run2, ih, wordLin, Lin2.eval_andThen]

/-- The order of the certificates: `v` lies below `w` in both coordinates and strictly
below in the first. -/
def Lt2 (v w : Nat × Nat) : Prop := v.1 < w.1 ∧ v.2 ≤ w.2

/-- A map whose top-left entry is at least `1` preserves `Lt2`. -/
theorem Lin2.eval_lt2 (p : Lin2) (hp : 1 ≤ p.m11) {v w : Nat × Nat} (h : Lt2 v w) :
    Lt2 (p.eval v) (p.eval w) := by
  obtain ⟨h1, h2⟩ := h
  have a1 := Nat.mul_lt_mul_of_pos_left h1 hp
  have a2 := Nat.mul_le_mul_left p.m12 h2
  have a3 := Nat.mul_le_mul_left p.m21 (Nat.le_of_lt h1)
  have a4 := Nat.mul_le_mul_left p.m22 h2
  simp only [Lt2, Lin2.eval]
  omega

/-- When every letter has top-left entry at least `1`, reading a string preserves `Lt2`. -/
theorem run2_lt2 (I : Letter → Lin2) (hI : ∀ s, 1 ≤ (I s).m11) {v w : Nat × Nat}
    (h : Lt2 v w) (u : List Letter) : Lt2 (run2 I v u) (run2 I w u) := by
  induction u generalizing v w with
  | nil => exact h
  | cons s u ih => exact ih ((I s).eval_lt2 (hI s) h)

/-- The map `q` lies below `p`: every matrix and vector entry is at most that of `p`, and
the first vector entry strictly below. -/
def Lin2.Below (q p : Lin2) : Prop :=
  q.m11 ≤ p.m11 ∧ q.m12 ≤ p.m12 ∧ q.m21 ≤ p.m21 ∧ q.m22 ≤ p.m22 ∧ q.c1 < p.c1 ∧ q.c2 ≤ p.c2

/-- A map below `p` takes every pair `Lt2`-below its value under `p`. -/
theorem Lin2.eval_lt2_of_below {q p : Lin2} (h : q.Below p) (v : Nat × Nat) :
    Lt2 (q.eval v) (p.eval v) := by
  obtain ⟨h11, h12, h21, h22, hc1, hc2⟩ := h
  have a1 := Nat.mul_le_mul_right v.1 h11
  have a2 := Nat.mul_le_mul_right v.2 h12
  have a3 := Nat.mul_le_mul_right v.1 h21
  have a4 := Nat.mul_le_mul_right v.2 h22
  simp only [Lt2, Lin2.eval]
  omega

/-- The certificate check for the interpretation `I` and the rules `R`: every letter has
top-left entry at least `1`, and on every rule the map of the right side lies below the map
of the left side. -/
def lin2Check (I : Letter → Lin2) (R : List Rule) : Bool :=
  allLetters.all (fun s => decide (1 ≤ (I s).m11)) &&
    R.all (fun p =>
      let q := wordLin I p.2
      let l := wordLin I p.1
      decide (q.m11 ≤ l.m11) && decide (q.m12 ≤ l.m12) && decide (q.m21 ≤ l.m21) &&
        decide (q.m22 ≤ l.m22) && decide (q.c1 < l.c1) && decide (q.c2 ≤ l.c2))

/-- Under a passing check, every step lowers the value read from `(0, 0)` in the order
`Lt2`. -/
theorem run2_lt2_of_srsStep {I : Letter → Lin2} {R : List Rule} (hc : lin2Check I R = true)
    {x y : List Letter} (h : SrsStep R x y) : Lt2 (run2 I (0, 0) y) (run2 I (0, 0) x) := by
  simp only [lin2Check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc
  obtain ⟨hI, hR⟩ := hc
  cases h with
  | @rw l r u v hm =>
    obtain ⟨⟨⟨⟨⟨h11, h12⟩, h21⟩, h22⟩, hc1⟩, hc2⟩ := hR _ hm
    have hb : (wordLin I r).Below (wordLin I l) := ⟨h11, h12, h21, h22, hc1, hc2⟩
    simp only [run2_append]
    apply run2_lt2 I (fun s => hI s (mem_allLetters s))
    rw [run2_eq_eval I _ r, run2_eq_eval I _ l]
    exact Lin2.eval_lt2_of_below hb _

/-- **Soundness of two-dimensional matrix certificates:** if `lin2Check I R` passes, `R`
terminates on all strings. -/
theorem srsTerminates_of_lin2Check {I : Letter → Lin2} {R : List Rule}
    (hc : lin2Check I R = true) : SrsTerminates R := by
  intro w
  have hwf := (InvImage.wf (fun x => (run2 I (0, 0) x).1) Nat.lt_wfRel.wf).apply w
  exact Subrelation.accessible (fun h => (run2_lt2_of_srsStep hc h).1) hwf

/-! ## The system without `f1 → 0t` -/

/-- A matrix interpretation for the system without `f1 → 0t`, found by a z3 search. Writing
`[a, b; c, d] + (e, g)` for the map `(x, y) ↦ (a x + b y + e, c x + d y + g)`:
`f ↦ [1, 1; 0, 0] + (1, 0)`, `t ↦ [2, 2; 0, 2] + (0, 2)`, `0 ↦ [3, 0; 0, 3] + (3, 0)`,
`1 ↦ [2, 2; 0, 0] + (1, 0)`, `2 ↦ [2, 3; 0, 1] + (1, 0)`, `▷ ↦ [2, 2; 1, 1] + (2, 2)` and
`◁ ↦ [2, 2; 1, 1] + (1, 1)`. -/
def dropF1Interp : Letter → Lin2
  | .f => ⟨1, 1, 0, 0, 1, 0⟩
  | .t => ⟨2, 2, 0, 2, 0, 2⟩
  | .d0 => ⟨3, 0, 0, 3, 3, 0⟩
  | .d1 => ⟨2, 2, 0, 0, 1, 0⟩
  | .d2 => ⟨2, 3, 0, 1, 1, 0⟩
  | .start => ⟨2, 2, 1, 1, 2, 2⟩
  | .stop => ⟨2, 2, 1, 1, 1, 1⟩

/-- The interpretation `dropF1Interp` passes the check for the system without `f1 → 0t`. -/
theorem lin2Check_yahDrop_f1 : lin2Check dropF1Interp (yahDrop 3) = true := by decide

/-- **A second weakened Yolcu-Aaronson-Heule system terminates:** without the rule
`f1 → 0t`, every rewrite sequence on every string of the seven letters is finite. -/
theorem srsTerminates_yahDrop_f1 : SrsTerminates (yahDrop 3) :=
  srsTerminates_of_lin2Check lin2Check_yahDrop_f1

end Rewriting

end SolveCollatz
