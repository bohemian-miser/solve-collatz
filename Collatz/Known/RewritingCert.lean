/-
Copyright (c) 2026 The solve-collatz contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Collatz.Known.RewritingSystem

/-!
# The Yolcu-Aaronson-Heule system on all strings, and affine termination certificates

`RewritingSystem.lean` works with the words `▷ w ◁` only. The termination certificates of
E. Yolcu, S. Aaronson, M. J. H. Heule (CADE-28, 2021; J. Automated Reasoning 67, 2023) are
about all strings over the seven letters `f, t, 0, 1, 2, ▷, ◁`, with markers anywhere. This
file (`STRUCT-005A`) states that system and checks certificates for it:

* `SrsStep R` rewrites `u l v` to `u r v` for a rule `(l, r)` of the list `R`, and
  `yahRules` is the 11-rule list of the paper.
* `terminates_of_srsTerminates`: termination on all strings implies termination on the
  words `▷ w ◁`, so it implies the conjecture (`collatzConjecture_of_srsTerminates`). This is
  the easy half of the paper's Lemma 3.16; the converse is not proved here.
* `srsTerminates_of_affCheck`: an affine interpretation, one map `x ↦ a x + b` with `a ≥ 1`
  per letter, that lowers both coefficients on every rule proves termination. The check
  `affCheck` is a `Bool` evaluated by `decide`.
* `srsTerminates_yahDrop_endT`: the system without the rule `t◁ → 2◁` terminates, by the
  interpretation `f, t ↦ x + 1`, `0, 1, 2 ↦ 2x`, `▷ ↦ x + 3`, `◁ ↦ x`. This interpretation
  was found for this file by a small SMT search; it is not copied from the paper.

The system without `t◁ → 2◁` is the easy case: that rule is the only one that turns a binary
digit into a ternary one. A search over interpretations of this form with `a ≤ 4`, `b ≤ 6`
finds none for the other ten weakened systems. `RewritingMatrixCert.lean` checks 2×2 matrix
interpretations and uses one for the system without `f1 → 0t`.
-/

@[expose] public section

namespace SolveCollatz

namespace Rewriting

/-- The seven letters: binary digits `f`, `t`, ternary digits `d0`, `d1`, `d2`, the start
marker `start` (`▷`) and the end marker `stop` (`◁`). -/
inductive Letter where
  | f
  | t
  | d0
  | d1
  | d2
  | start
  | stop

/-- A letter of the inner word `w` of `▷ w ◁` as a letter of the seven-letter alphabet. -/
def Sym.toLetter : Sym → Letter
  | .f => .f
  | .t => .t
  | .d0 => .d0
  | .d1 => .d1
  | .d2 => .d2

/-- A rewrite rule `l → r`. -/
abbrev Rule := List Letter × List Letter

/-- One rewrite step anywhere in a string: `u l v → u r v` for a rule `(l, r)` of `R`. -/
inductive SrsStep (R : List Rule) : List Letter → List Letter → Prop
  /-- Apply the rule `(l, r)` between the context `u` and `v`. -/
  | rw {l r : List Letter} (u v : List Letter) (h : (l, r) ∈ R) :
      SrsStep R (u ++ l ++ v) (u ++ r ++ v)

/-- Termination of `R` on all strings, in the constructive sense: every string is
accessible for the converse of `SrsStep R`. -/
def SrsTerminates (R : List Rule) : Prop := ∀ w, Acc (fun y x => SrsStep R x y) w

/-- The 11 rules of Yolcu-Aaronson-Heule, in the order of `Step`: `f◁ → ◁`, `t◁ → 2◁`,
the six auxiliary rules `f0 → 0f`, `f1 → 0t`, `f2 → 1f`, `t0 → 1t`, `t1 → 2f`, `t2 → 2t`,
and the start rules `▷0 → ▷t`, `▷1 → ▷ff`, `▷2 → ▷ft`. -/
def yahRules : List Rule :=
  [([.f, .stop], [.stop]), ([.t, .stop], [.d2, .stop]),
   ([.f, .d0], [.d0, .f]), ([.f, .d1], [.d0, .t]), ([.f, .d2], [.d1, .f]),
   ([.t, .d0], [.d1, .t]), ([.t, .d1], [.d2, .f]), ([.t, .d2], [.d2, .t]),
   ([.start, .d0], [.start, .t]), ([.start, .d1], [.start, .f, .f]),
   ([.start, .d2], [.start, .f, .t])]

/-- The weakened system with rule number `i` of `yahRules` removed (counting from `0`). -/
def yahDrop (i : Nat) : List Rule := yahRules.eraseIdx i

/-! ## From all strings to the words `▷ w ◁` -/

/-- The string `▷ w ◁` of an inner word `w`. -/
def mark (w : List Sym) : List Letter := .start :: w.map Sym.toLetter ++ [.stop]

/-- A step given by a rule and a context, with the two strings written in any form. -/
theorem srsStep_of_eq {R : List Rule} {x y : List Letter} (u v : List Letter)
    {l r : List Letter} (h : (l, r) ∈ R) (hx : x = u ++ l ++ v) (hy : y = u ++ r ++ v) :
    SrsStep R x y := hx ▸ hy ▸ SrsStep.rw u v h

/-- An auxiliary rule `a b → c d` applied inside `▷ u a b v ◁`. -/
theorem srsStep_mark_swap (u v : List Sym) (a b c d : Sym)
    (h : ([a.toLetter, b.toLetter], [c.toLetter, d.toLetter]) ∈ yahRules) :
    SrsStep yahRules (mark (u ++ a :: b :: v)) (mark (u ++ c :: d :: v)) :=
  srsStep_of_eq (.start :: u.map Sym.toLetter) (v.map Sym.toLetter ++ [.stop]) h
    (by simp [mark]) (by simp [mark])

/-- A start rule `▷ a → ▷ x` applied to `▷ a v ◁`. -/
theorem srsStep_mark_start (v x : List Sym) (a : Sym)
    (h : ([.start, a.toLetter], .start :: x.map Sym.toLetter) ∈ yahRules) :
    SrsStep yahRules (mark (a :: v)) (mark (x ++ v)) :=
  srsStep_of_eq [] (v.map Sym.toLetter ++ [.stop]) h (by simp [mark]) (by simp [mark])

/-- The rule `f◁ → ◁` applied to `▷ u f ◁`. -/
theorem srsStep_mark_endF (u : List Sym) :
    SrsStep yahRules (mark (u ++ [.f])) (mark u) :=
  srsStep_of_eq (.start :: u.map Sym.toLetter) [] (l := [.f, .stop]) (r := [.stop])
    (by simp [yahRules]) (by simp [mark, Sym.toLetter]) (by simp [mark])

/-- The rule `t◁ → 2◁` applied to `▷ u t ◁`. -/
theorem srsStep_mark_endT (u : List Sym) :
    SrsStep yahRules (mark (u ++ [.t])) (mark (u ++ [.d2])) :=
  srsStep_of_eq (.start :: u.map Sym.toLetter) [] (l := [.t, .stop]) (r := [.d2, .stop])
    (by simp [yahRules]) (by simp [mark, Sym.toLetter]) (by simp [mark, Sym.toLetter])

/-- Every step of `Step` on `w` is a step of `yahRules` on the string `▷ w ◁`. -/
theorem Step.toSrs {w w' : List Sym} (h : Step w w') :
    SrsStep yahRules (mark w) (mark w') := by
  cases h with
  | endF _ => exact srsStep_mark_endF _
  | endT _ => exact srsStep_mark_endT _
  | f0 u v => exact srsStep_mark_swap u v _ _ _ _ (by simp [yahRules, Sym.toLetter])
  | f1 u v => exact srsStep_mark_swap u v _ _ _ _ (by simp [yahRules, Sym.toLetter])
  | f2 u v => exact srsStep_mark_swap u v _ _ _ _ (by simp [yahRules, Sym.toLetter])
  | t0 u v => exact srsStep_mark_swap u v _ _ _ _ (by simp [yahRules, Sym.toLetter])
  | t1 u v => exact srsStep_mark_swap u v _ _ _ _ (by simp [yahRules, Sym.toLetter])
  | t2 u v => exact srsStep_mark_swap u v _ _ _ _ (by simp [yahRules, Sym.toLetter])
  | s0 v => exact srsStep_mark_start v [.t] _ (by simp [yahRules, Sym.toLetter])
  | s1 v => exact srsStep_mark_start v [.f, .f] _ (by simp [yahRules, Sym.toLetter])
  | s2 v => exact srsStep_mark_start v [.f, .t] _ (by simp [yahRules, Sym.toLetter])

/-- If `▷ w ◁` is accessible for the all-strings system, `w` is accessible for `Step`. -/
theorem acc_of_acc_mark {x : List Letter} (h : Acc (fun y x => SrsStep yahRules x y) x) :
    ∀ w, mark w = x → Acc (fun y x => Step x y) w := by
  induction h with
  | intro x _ ih =>
    intro w hw
    exact Acc.intro w fun w' hs => ih (mark w') (hw ▸ hs.toSrs) w' rfl

/-- Termination of the 11-rule system on all strings implies the Collatz conjecture: for
`n = val w`, the string `▷ w ◁` is accessible, so `w` is, so the orbit of `n` reaches `1`. -/
theorem collatzConjecture_of_srsTerminates (h : SrsTerminates yahRules) :
    CollatzConjecture := by
  intro n hn
  obtain ⟨w, rfl⟩ := exists_val hn
  exact reaches_of_acc (acc_of_acc_mark (h (mark w)) w rfl)

/-- **Lemma 3.16, easy half:** termination of the 11-rule system on all strings implies
termination on the words `▷ w ◁`. -/
theorem terminates_of_srsTerminates (h : SrsTerminates yahRules) : Terminates :=
  terminates_of_collatzConjecture (collatzConjecture_of_srsTerminates h)

/-! ## Affine interpretations -/

/-- The affine map `x ↦ a x + b` on the natural numbers. -/
structure Aff where
  /-- The slope. -/
  a : Nat
  /-- The constant term. -/
  b : Nat

/-- The value of the affine map `p` at `x`. -/
def Aff.eval (p : Aff) (x : Nat) : Nat := p.a * x + p.b

/-- The affine map `p` followed by `q`: `x ↦ q (p x)`. -/
def Aff.andThen (p q : Aff) : Aff := ⟨q.a * p.a, q.a * p.b + q.b⟩

/-- `p.andThen q` evaluates `p`, then `q`. -/
theorem Aff.eval_andThen (p q : Aff) (x : Nat) : (p.andThen q).eval x = q.eval (p.eval x) := by
  simp only [Aff.andThen, Aff.eval, Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]

/-- The affine map of a string, applying the maps of its letters from left to right. -/
def wordAff (I : Letter → Aff) : List Letter → Aff
  | [] => ⟨1, 0⟩
  | s :: w => (I s).andThen (wordAff I w)

/-- The value of the string `w` read from left to right from `x`, each letter applying its
affine map. -/
def run (I : Letter → Aff) (x : Nat) : List Letter → Nat
  | [] => x
  | s :: w => run I ((I s).eval x) w

/-- Reading `u ++ v` reads `u`, then `v`. -/
theorem run_append (I : Letter → Aff) (x : Nat) (u v : List Letter) :
    run I x (u ++ v) = run I (run I x u) v := by
  induction u generalizing x with
  | nil => rfl
  | cons s u ih => exact ih _

/-- Reading `w` from `x` is evaluating its affine map at `x`. -/
theorem run_eq_eval (I : Letter → Aff) (x : Nat) (w : List Letter) :
    run I x w = (wordAff I w).eval x := by
  induction w generalizing x with
  | nil => simp [run, wordAff, Aff.eval]
  | cons s w ih => rw [run, ih, wordAff, Aff.eval_andThen]

/-- When every letter has slope at least `1`, reading a string is strictly increasing in the
starting value. -/
theorem run_lt_run (I : Letter → Aff) (hI : ∀ s, 1 ≤ (I s).a) {x y : Nat} (hxy : x < y)
    (w : List Letter) : run I x w < run I y w := by
  induction w generalizing x y with
  | nil => exact hxy
  | cons s w ih =>
    apply ih
    have := Nat.mul_lt_mul_of_pos_left hxy (hI s)
    simp only [Aff.eval]
    omega

/-- A rule whose right side has a smaller slope and a strictly smaller constant term than its
left side lowers the value read from every starting point. -/
theorem run_rule_lt (I : Letter → Aff) {l r : List Letter} (ha : (wordAff I r).a ≤ (wordAff I l).a)
    (hb : (wordAff I r).b < (wordAff I l).b) (x : Nat) : run I x r < run I x l := by
  rw [run_eq_eval, run_eq_eval]
  have := Nat.mul_le_mul_right x ha
  simp only [Aff.eval]
  omega

/-- All seven letters. -/
def allLetters : List Letter := [.f, .t, .d0, .d1, .d2, .start, .stop]

/-- Every letter is in `allLetters`. -/
theorem mem_allLetters (s : Letter) : s ∈ allLetters := by
  cases s <;> simp [allLetters]

/-- The certificate check for the interpretation `I` and the rules `R`: every letter has
slope at least `1`, and on every rule the right side has slope at most and constant term
strictly below those of the left side. -/
def affCheck (I : Letter → Aff) (R : List Rule) : Bool :=
  allLetters.all (fun s => decide (1 ≤ (I s).a)) &&
    R.all (fun p => decide ((wordAff I p.2).a ≤ (wordAff I p.1).a) &&
      decide ((wordAff I p.2).b < (wordAff I p.1).b))

/-- Under a passing check, every step lowers the value read from `0`. -/
theorem run_lt_of_srsStep {I : Letter → Aff} {R : List Rule} (hc : affCheck I R = true)
    {x y : List Letter} (h : SrsStep R x y) : run I 0 y < run I 0 x := by
  simp only [affCheck, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc
  obtain ⟨hI, hR⟩ := hc
  cases h with
  | rw u v hm =>
    obtain ⟨ha, hb⟩ := hR _ hm
    simp only [run_append]
    exact run_lt_run I (fun s => hI s (mem_allLetters s)) (run_rule_lt I ha hb _) v

/-- **Soundness of affine certificates:** if `affCheck I R` passes, `R` terminates on all
strings. -/
theorem srsTerminates_of_affCheck {I : Letter → Aff} {R : List Rule}
    (hc : affCheck I R = true) : SrsTerminates R := by
  intro w
  have hwf := (InvImage.wf (run I 0) Nat.lt_wfRel.wf).apply w
  exact Subrelation.accessible (fun h => run_lt_of_srsStep hc h) hwf

/-! ## The system without `t◁ → 2◁` -/

/-- The interpretation `f, t ↦ x + 1`, `0, 1, 2 ↦ 2x`, `▷ ↦ x + 3`, `◁ ↦ x`. -/
def dropEndTInterp : Letter → Aff
  | .f | .t => ⟨1, 1⟩
  | .d0 | .d1 | .d2 => ⟨2, 0⟩
  | .start => ⟨1, 3⟩
  | .stop => ⟨1, 0⟩

/-- The interpretation `dropEndTInterp` passes the check for the system without `t◁ → 2◁`. -/
theorem affCheck_yahDrop_endT : affCheck dropEndTInterp (yahDrop 1) = true := by decide

/-- **A weakened Yolcu-Aaronson-Heule system terminates:** without the rule `t◁ → 2◁`, every
rewrite sequence on every string of the seven letters is finite. -/
theorem srsTerminates_yahDrop_endT : SrsTerminates (yahDrop 1) :=
  srsTerminates_of_affCheck affCheck_yahDrop_endT

end Rewriting

end SolveCollatz
