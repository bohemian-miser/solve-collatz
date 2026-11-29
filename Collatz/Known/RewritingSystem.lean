/-
Copyright (c) 2026 The solve-collatz contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Challenge
public import Collatz.Core.Basic

/-!
# The Yolcu-Aaronson-Heule rewriting system (`STRUCT-005`)

E. Yolcu, S. Aaronson, M. J. H. Heule, *An Automated Approach to the Collatz Conjecture*,
CADE-28 (2021) and J. Automated Reasoning 67 (2023), art. 15, Section 3, encode the
conjecture as termination of an 11-rule string rewriting system over the binary digits
`f` (0), `t` (1), the ternary digits `0, 1, 2` and the end markers `▷`, `◁`. A word
`▷ w ◁` is read left to right starting from `1` (the value of `▷`): `f` maps `x` to `2x`,
`t` maps `x` to `2x + 1`, and the ternary digit `d` maps `x` to `3x + d`.

* dynamic rules `f◁ → ◁` and `t◁ → 2◁` apply the map `x ↦ x/2`, `x ↦ (3x+1)/2`;
* auxiliary rules `f0 → 0f`, `f1 → 0t`, `f2 → 1f`, `t0 → 1t`, `t1 → 2f`, `t2 → 2t`
  move a ternary digit left past a binary one without changing the value;
* start rules `▷0 → ▷t`, `▷1 → ▷ff`, `▷2 → ▷ft` turn a leading ternary digit into binary.

Only the inner word `w` of `▷ w ◁` is represented; the markers are implicit. This file
proves, in core Lean, that the conjecture is equivalent to termination on these words,
in both the constructive (`Acc`) and the classical (no infinite rewrite sequence) sense:

* `collatzConjecture_iff_terminates` and `collatzConjecture_iff_noInfiniteRewrite`.

The paper's Theorem 3.17 is stated for all strings, with markers anywhere; its Lemma 3.16
reduces that to the words above. `RewritingCert.lean` states the all-strings system, proves
that its termination implies termination here (the easy half of Lemma 3.16), and checks
termination certificates for weakened systems. For the direction termination implies the
conjecture, the form here is the stronger one (termination on fewer words is assumed).

The proof follows A. D'Ambrosio's Mathlib formalization (`Collatz/Rewriting.lean` in
github.com/andresdambrosio/Collatz, Apache-2.0; PRIOR_WORK id `YAH-DAMBROSIO`), whose
`collatz_iff_terminates` states the same equivalence for the accelerated map; here it is
rewritten against `collatzIter` from `Challenge.lean` with no Mathlib.
-/

public section

namespace SolveCollatz

namespace Rewriting

/-- The five letters of the inner word: binary digits `f`, `t` and ternary digits
`d0`, `d1`, `d2`. -/
inductive Sym where
  | f
  | t
  | d0
  | d1
  | d2

/-- The action of one letter on the value read so far: `f` gives `2x`, `t` gives `2x + 1`,
and the ternary digit `d` gives `3x + d`. -/
def Sym.act : Sym → Nat → Nat
  | .f, x => 2 * x
  | .t, x => 2 * x + 1
  | .d0, x => 3 * x
  | .d1, x => 3 * x + 1
  | .d2, x => 3 * x + 2

/-- Whether a letter is a binary digit. -/
def Sym.isBin : Sym → Bool
  | .f | .t => true
  | _ => false

/-- The value of the word `w` read left to right from the starting value `x`. -/
def valFrom (x : Nat) : List Sym → Nat
  | [] => x
  | s :: r => valFrom (s.act x) r

/-- The value of `▷ w ◁`: the word read from `1`, the value of the start marker. -/
def val (w : List Sym) : Nat := valFrom 1 w

/-- One rewrite step on the inner word of `▷ w ◁` (the 11 rules of the paper's system). -/
inductive Step : List Sym → List Sym → Prop
  /-- `f◁ → ◁`. -/
  | endF (u : List Sym) : Step (u ++ [.f]) u
  /-- `t◁ → 2◁`. -/
  | endT (u : List Sym) : Step (u ++ [.t]) (u ++ [.d2])
  /-- `f0 → 0f`. -/
  | f0 (u v : List Sym) : Step (u ++ .f :: .d0 :: v) (u ++ .d0 :: .f :: v)
  /-- `f1 → 0t`. -/
  | f1 (u v : List Sym) : Step (u ++ .f :: .d1 :: v) (u ++ .d0 :: .t :: v)
  /-- `f2 → 1f`. -/
  | f2 (u v : List Sym) : Step (u ++ .f :: .d2 :: v) (u ++ .d1 :: .f :: v)
  /-- `t0 → 1t`. -/
  | t0 (u v : List Sym) : Step (u ++ .t :: .d0 :: v) (u ++ .d1 :: .t :: v)
  /-- `t1 → 2f`. -/
  | t1 (u v : List Sym) : Step (u ++ .t :: .d1 :: v) (u ++ .d2 :: .f :: v)
  /-- `t2 → 2t`. -/
  | t2 (u v : List Sym) : Step (u ++ .t :: .d2 :: v) (u ++ .d2 :: .t :: v)
  /-- `▷0 → ▷t`. -/
  | s0 (v : List Sym) : Step (.d0 :: v) (.t :: v)
  /-- `▷1 → ▷ff`. -/
  | s1 (v : List Sym) : Step (.d1 :: v) (.f :: .f :: v)
  /-- `▷2 → ▷ft`. -/
  | s2 (v : List Sym) : Step (.d2 :: v) (.f :: .t :: v)

/-- Termination in the constructive sense: every word is accessible for the converse of
`Step`, so every rewrite sequence from it is finite. -/
def Terminates : Prop := ∀ w, Acc (fun y x => Step x y) w

/-- Termination in the classical sense: there is no infinite rewrite sequence. -/
def NoInfiniteRewrite : Prop := ¬ ∃ g : Nat → List Sym, ∀ i, Step (g i) (g (i + 1))

/-! ## Values -/

/-- Reading `u ++ v` from `x` reads `u`, then `v` from the result. -/
theorem valFrom_append (x : Nat) (u v : List Sym) :
    valFrom x (u ++ v) = valFrom (valFrom x u) v := by
  induction u generalizing x with
  | nil => rfl
  | cons s u ih => exact ih (s.act x)

/-- Reading a word never decreases the value. -/
theorem le_valFrom (x : Nat) (w : List Sym) : x ≤ valFrom x w := by
  induction w generalizing x with
  | nil => exact Nat.le_refl x
  | cons s r ih =>
    refine Nat.le_trans ?_ (ih (s.act x))
    cases s <;> simp only [Sym.act] <;> omega

/-- A non-empty word has value at least `2`, so `▷◁` is the only word of value `1`. -/
theorem one_lt_val {w : List Sym} (hw : w ≠ []) : 1 < val w := by
  cases w with
  | nil => exact absurd rfl hw
  | cons s r =>
    have := le_valFrom (s.act 1) r
    unfold val valFrom
    cases s <;> simp only [Sym.act] at this ⊢ <;> omega

/-- Every positive integer is the value of some word (its binary expansion after the
leading `1`). -/
theorem exists_val {n : Nat} (hn : 0 < n) : ∃ w, val w = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n < 2
    · exact ⟨[], by simp only [val, valFrom]; omega⟩
    · obtain ⟨w, hw⟩ := ih (n / 2) (by omega) (by omega)
      by_cases he : n % 2 = 0
      · refine ⟨w ++ [.f], ?_⟩
        simp only [val, valFrom_append, valFrom, Sym.act] at hw ⊢
        omega
      · refine ⟨w ++ [.t], ?_⟩
        simp only [val, valFrom_append, valFrom, Sym.act] at hw ⊢
        omega

/-! ## A measure for the steps that keep the value -/

/-- The number of ternary digits in a word. -/
def tc : List Sym → Nat
  | [] => 0
  | s :: r => (if s.isBin then 0 else 1) + tc r

/-- The number of binary digits in a word. -/
def bc : List Sym → Nat
  | [] => 0
  | s :: r => (if s.isBin then 1 else 0) + bc r

/-- The number of inversions: pairs of a binary digit and a ternary digit to its right. -/
def inv : List Sym → Nat
  | [] => 0
  | s :: r => (if s.isBin then tc r else 0) + inv r

/-- `tc` is additive over concatenation. -/
theorem tc_append (u v : List Sym) : tc (u ++ v) = tc u + tc v := by
  induction u with
  | nil => simp [tc]
  | cons s u ih => simp only [List.cons_append, tc, ih]; omega

/-- Inversions of `u ++ v`: those inside `u`, those inside `v`, and one for each binary
digit of `u` and ternary digit of `v`. -/
theorem inv_append (u v : List Sym) : inv (u ++ v) = inv u + inv v + bc u * tc v := by
  induction u with
  | nil => simp [inv, bc]
  | cons s u ih =>
    simp only [List.cons_append, inv, bc, ih, tc_append]
    cases s <;> simp [Sym.isBin, Nat.add_mul] <;> omega

/-- The measure `(tc, inv)` of `w'` is lexicographically below that of `w`. -/
def RankLt (w' w : List Sym) : Prop :=
  tc w' < tc w ∨ (tc w' = tc w ∧ inv w' < inv w)

/-- An auxiliary rule (binary digit followed by ternary digit, swapped) lowers the rank. -/
theorem rankLt_swap (u v : List Sym) (a b c d : Sym) (ha : a.isBin = true)
    (hb : b.isBin = false) (hc : c.isBin = false) (hd : d.isBin = true) :
    RankLt (u ++ c :: d :: v) (u ++ a :: b :: v) := by
  right
  simp [tc_append, inv_append, tc, inv, ha, hb, hc, hd]

/-- A start rule (leading ternary digit made binary) lowers the number of ternary digits. -/
theorem rankLt_start (v x : List Sym) (b : Sym) (hb : b.isBin = false) (hx : tc x = 0) :
    RankLt (x ++ v) (b :: v) := by
  left
  simp [tc_append, tc, hx, hb]

/-! ## Classifying the steps -/

/-- Halving: `collatzStep (2x) = x`. -/
theorem collatzStep_two_mul (x : Nat) : collatzStep (2 * x) = x := by
  unfold collatzStep
  split <;> omega

/-- Two Collatz steps from an odd number: `2x + 1 ↦ 6x + 4 ↦ 3x + 2`. -/
theorem collatzStep_collatzStep_two_mul_add_one (x : Nat) :
    collatzStep (collatzStep (2 * x + 1)) = 3 * x + 2 := by
  have h : collatzStep (2 * x + 1) = 2 * (3 * x + 2) := by
    unfold collatzStep
    split <;> omega
  rw [h, collatzStep_two_mul]

/-- An auxiliary rule keeps the value when the two letters act alike on every `x`. -/
theorem val_swap (u v : List Sym) (a b c d : Sym) (h : ∀ x, b.act (a.act x) = d.act (c.act x)) :
    val (u ++ c :: d :: v) = val (u ++ a :: b :: v) := by
  simp only [val, valFrom_append, valFrom, h]

/-- Every step either applies one Collatz step, applies two Collatz steps to an odd value,
or keeps the value and lowers the rank. -/
theorem Step.classify {w w' : List Sym} (h : Step w w') :
    val w' = collatzStep (val w) ∨
      (val w % 2 = 1 ∧ val w' = collatzStep (collatzStep (val w))) ∨
      (val w' = val w ∧ RankLt w' w) := by
  cases h with
  | endF u =>
    left
    simp only [val, valFrom_append, valFrom, Sym.act, collatzStep_two_mul]
  | endT u =>
    right; left
    simp only [val, valFrom_append, valFrom, Sym.act]
    exact ⟨by omega, (collatzStep_collatzStep_two_mul_add_one _).symm⟩
  | f0 u v => exact Or.inr (Or.inr ⟨val_swap u v _ _ _ _ (fun x => by simp only [Sym.act]; omega),
      rankLt_swap u v _ _ _ _ rfl rfl rfl rfl⟩)
  | f1 u v => exact Or.inr (Or.inr ⟨val_swap u v _ _ _ _ (fun x => by simp only [Sym.act]; omega),
      rankLt_swap u v _ _ _ _ rfl rfl rfl rfl⟩)
  | f2 u v => exact Or.inr (Or.inr ⟨val_swap u v _ _ _ _ (fun x => by simp only [Sym.act]; omega),
      rankLt_swap u v _ _ _ _ rfl rfl rfl rfl⟩)
  | t0 u v => exact Or.inr (Or.inr ⟨val_swap u v _ _ _ _ (fun x => by simp only [Sym.act]; omega),
      rankLt_swap u v _ _ _ _ rfl rfl rfl rfl⟩)
  | t1 u v => exact Or.inr (Or.inr ⟨val_swap u v _ _ _ _ (fun x => by simp only [Sym.act]; omega),
      rankLt_swap u v _ _ _ _ rfl rfl rfl rfl⟩)
  | t2 u v => exact Or.inr (Or.inr ⟨val_swap u v _ _ _ _ (fun x => by simp only [Sym.act]; omega),
      rankLt_swap u v _ _ _ _ rfl rfl rfl rfl⟩)
  | s0 v => exact Or.inr (Or.inr ⟨rfl, rankLt_start v [.t] _ rfl rfl⟩)
  | s1 v => exact Or.inr (Or.inr ⟨rfl, rankLt_start v [.f, .f] _ rfl rfl⟩)
  | s2 v => exact Or.inr (Or.inr ⟨rfl, rankLt_start v [.f, .t] _ rfl rfl⟩)

/-- The empty word `▷◁` admits no step. -/
theorem not_step_nil {w' : List Sym} : ¬ Step [] w' := by
  intro h
  have hne : ∀ {x y : List Sym}, Step x y → x ≠ [] := by
    intro x y hs
    cases hs <;> simp
  exact hne h rfl

/-- A step inside `r` lifts to `s :: r` when `r` does not start with a ternary digit (so the
step is not a start rule, which only applies at the left end). -/
theorem Step.cons {r r' : List Sym} (h : Step r r') (s : Sym)
    (hr : ∀ v, r ≠ .d0 :: v ∧ r ≠ .d1 :: v ∧ r ≠ .d2 :: v) : Step (s :: r) (s :: r') := by
  cases h with
  | endF => exact Step.endF (s :: _)
  | endT => exact Step.endT (s :: _)
  | f0 => exact Step.f0 (s :: _) _
  | f1 => exact Step.f1 (s :: _) _
  | f2 => exact Step.f2 (s :: _) _
  | t0 => exact Step.t0 (s :: _) _
  | t1 => exact Step.t1 (s :: _) _
  | t2 => exact Step.t2 (s :: _) _
  | s0 v => exact absurd rfl (hr v).1
  | s1 v => exact absurd rfl (hr v).2.1
  | s2 v => exact absurd rfl (hr v).2.2

/-- **Progress:** every non-empty word admits a step, so `▷◁` (value `1`) is the only
normal form. -/
theorem exists_step : ∀ {w : List Sym}, w ≠ [] → ∃ w', Step w w'
  | [], h => absurd rfl h
  | [.f], _ => ⟨[], Step.endF []⟩
  | [.t], _ => ⟨[.d2], Step.endT []⟩
  | .d0 :: v, _ => ⟨_, Step.s0 v⟩
  | .d1 :: v, _ => ⟨_, Step.s1 v⟩
  | .d2 :: v, _ => ⟨_, Step.s2 v⟩
  | .f :: .d0 :: v, _ => ⟨_, Step.f0 [] v⟩
  | .f :: .d1 :: v, _ => ⟨_, Step.f1 [] v⟩
  | .f :: .d2 :: v, _ => ⟨_, Step.f2 [] v⟩
  | .t :: .d0 :: v, _ => ⟨_, Step.t0 [] v⟩
  | .t :: .d1 :: v, _ => ⟨_, Step.t1 [] v⟩
  | .t :: .d2 :: v, _ => ⟨_, Step.t2 [] v⟩
  | s :: .f :: v, _ => by
      obtain ⟨w', h⟩ := exists_step (w := .f :: v) (by simp)
      exact ⟨_, h.cons s (by simp)⟩
  | s :: .t :: v, _ => by
      obtain ⟨w', h⟩ := exists_step (w := .t :: v) (by simp)
      exact ⟨_, h.cons s (by simp)⟩

/-! ## The equivalence -/

/-- If `w` rewrites to `w'` and the value of `w'` reaches `1`, so does the value of `w`. -/
theorem reaches_of_step {w w' : List Sym} (hs : Step w w')
    (h : ∃ k, collatzIter k (val w') = 1) : ∃ k, collatzIter k (val w) = 1 := by
  obtain ⟨k, hk⟩ := h
  rcases hs.classify with hv | ⟨-, hv⟩ | ⟨hv, -⟩
  · exact ⟨k + 1, by rw [Nat.add_comm, ← collatzIter_add]; rw [hv] at hk; exact hk⟩
  · exact ⟨k + 2, by rw [Nat.add_comm, ← collatzIter_add]; rw [hv] at hk; exact hk⟩
  · exact ⟨k, by rw [← hv]; exact hk⟩

/-- If every rewrite sequence from `w` is finite, the Collatz orbit of `val w` reaches `1`. -/
theorem reaches_of_acc {w : List Sym} (h : Acc (fun y x => Step x y) w) :
    ∃ k, collatzIter k (val w) = 1 := by
  induction h with
  | intro w _ ih =>
    by_cases hw : w = []
    · exact ⟨0, by rw [hw]; rfl⟩
    · obtain ⟨w', hs⟩ := exists_step hw
      exact reaches_of_step hs (ih w' hs)

/-- Inner induction for `acc_of_collatzIter`: on the rank, for a fixed number `k` of Collatz
steps, assuming the claim for every smaller number of steps. -/
theorem acc_of_collatzIter_rank (k : Nat)
    (ihk : ∀ m, m < k → ∀ w, collatzIter m (val w) = 1 → Acc (fun y x => Step x y) w) :
    ∀ a b w, tc w = a → inv w = b → collatzIter k (val w) = 1 →
      Acc (fun y x => Step x y) w := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a iha =>
  intro b
  induction b using Nat.strongRecOn with
  | ind b ihb =>
  intro w ha hb hw
  refine Acc.intro w fun w' hs => ?_
  have hpos : 1 < val w := one_lt_val fun h => not_step_nil (h ▸ hs)
  rcases hs.classify with hv | ⟨hodd, hv⟩ | ⟨hv, hr⟩
  · obtain _ | m := k
    · exact absurd hw (by simp only [collatzIter]; omega)
    · exact ihk m (by omega) w' (by rw [hv]; exact hw)
  · obtain _ | _ | m := k
    · exact absurd hw (by simp only [collatzIter]; omega)
    · have h3 : collatzStep (val w) = 3 * val w + 1 := by
        unfold collatzStep
        split <;> omega
      simp only [collatzIter, h3] at hw
      omega
    · exact ihk m (by omega) w' (by rw [hv]; exact hw)
  · rcases hr with hlt | ⟨heq, hlt⟩
    · exact iha (tc w') (by omega) (inv w') w' rfl rfl (by rw [hv]; exact hw)
    · exact ihb (inv w') (by omega) w' (by omega) rfl (by rw [hv]; exact hw)

/-- If the Collatz orbit of `val w` reaches `1`, every rewrite sequence from `w` is finite. -/
theorem acc_of_collatzIter (k : Nat) :
    ∀ w, collatzIter k (val w) = 1 → Acc (fun y x => Step x y) w := by
  induction k using Nat.strongRecOn with
  | ind k ihk => exact fun w => acc_of_collatzIter_rank k ihk (tc w) (inv w) w rfl rfl

/-- An accessible word starts no infinite rewrite sequence. -/
theorem no_chain_of_acc {w : List Sym} (h : Acc (fun y x => Step x y) w) :
    ∀ g : Nat → List Sym, g 0 = w → ¬ ∀ i, Step (g i) (g (i + 1)) := by
  induction h with
  | intro w _ ih =>
    intro g hg hchain
    exact ih (g 1) (hg ▸ hchain 0) (fun i => g (i + 1)) rfl (fun i => hchain (i + 1))

/-- **Collatz implies termination:** if every positive integer reaches `1`, every rewrite
sequence of the system is finite. -/
theorem terminates_of_collatzConjecture (h : CollatzConjecture) : Terminates := by
  intro w
  obtain ⟨k, hk⟩ := h (val w) (Nat.lt_of_lt_of_le Nat.one_pos (le_valFrom 1 w))
  exact acc_of_collatzIter k w hk

/-- Constructive termination implies classical termination. -/
theorem noInfiniteRewrite_of_terminates (h : Terminates) : NoInfiniteRewrite := by
  rintro ⟨g, hg⟩
  exact no_chain_of_acc (h (g 0)) g rfl hg

/-- **Termination implies Collatz:** if the system has no infinite rewrite sequence, every
positive integer reaches `1`. A word whose value never reaches `1` is non-empty, so it has a
step, and the next word's value does not reach `1` either; iterating gives an infinite
sequence. -/
theorem collatzConjecture_of_noInfiniteRewrite (h : NoInfiniteRewrite) :
    CollatzConjecture := by
  intro n hn
  obtain ⟨w, rfl⟩ := exists_val hn
  apply Classical.byContradiction
  intro hne
  have hnext : ∀ x : {x : List Sym // ¬ ∃ k, collatzIter k (val x) = 1},
      ∃ y : {y : List Sym // ¬ ∃ k, collatzIter k (val y) = 1}, Step x.1 y.1 := by
    intro ⟨x, hx⟩
    have hx0 : x ≠ [] := fun h0 => hx ⟨0, by rw [h0]; rfl⟩
    obtain ⟨y, hs⟩ := exists_step hx0
    exact ⟨⟨y, fun hy => hx (reaches_of_step hs hy)⟩, hs⟩
  let next := fun x => Classical.choose (hnext x)
  let seq : Nat → {x : List Sym // ¬ ∃ k, collatzIter k (val x) = 1} :=
    fun i => Nat.rec ⟨w, hne⟩ (fun _ x => next x) i
  exact h ⟨fun i => (seq i).1, fun i => Classical.choose_spec (hnext (seq i))⟩

/-- **Yolcu-Aaronson-Heule (2021), Theorem 3.17, on the words `▷ w ◁`:** the Collatz
conjecture holds if and only if every rewrite sequence of the 11-rule system is finite
(constructive form). -/
theorem collatzConjecture_iff_terminates : CollatzConjecture ↔ Terminates :=
  ⟨terminates_of_collatzConjecture,
    fun h => collatzConjecture_of_noInfiniteRewrite (noInfiniteRewrite_of_terminates h)⟩

/-- **Yolcu-Aaronson-Heule (2021), Theorem 3.17, on the words `▷ w ◁`:** the Collatz
conjecture holds if and only if the 11-rule system has no infinite rewrite sequence. -/
theorem collatzConjecture_iff_noInfiniteRewrite : CollatzConjecture ↔ NoInfiniteRewrite :=
  ⟨fun h => noInfiniteRewrite_of_terminates (terminates_of_collatzConjecture h),
    collatzConjecture_of_noInfiniteRewrite⟩

end Rewriting

end SolveCollatz
