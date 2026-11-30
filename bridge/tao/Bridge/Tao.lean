/-
Copyright (c) 2026 The solve-collatz contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TaoCollatz.Statement
import Collatz.Known.TaoBridge

/-!
# `BRIDGE-004` (`IMPORT-001`): `gotrevor/tao-collatz` → `SolveCollatz.TaoAlmostBoundedConjecture`

This isolated Mathlib bridge module combines:
* `TaoCollatz.Statement` from `gotrevor/tao-collatz` (`907302e`), which unconditionally proves
  `TaoCollatz.tao_collatz` (Theorem 1.3 of Tao 2019, `arXiv:1909.03562`) and
  `TaoCollatz.tao_collatz_quantitative` (Theorem 3.1);
* `Collatz.Known.TaoBridge` from the pure-core `solve-collatz` library, which defines
  `SolveCollatz.TaoAlmostBoundedConjecture`, `SolveCollatz.OrbitMinLe`,
  `SolveCollatz.UnboundedBelow`, `SolveCollatz.HasLogDensityOne`, and derives the `KNOWN-004`
  corollaries (`tao_almost_bounded_implies_log_density_finite_stopping`,
  `tao_almost_bounded_implies_log_density_bitLen`).

Combining both in a single Lean 4.36.0 kernel proves `SolveCollatz.TaoAlmostBoundedConjecture`
unconditionally with standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace SolveCollatz.Bridge

/-! ### Step (a): Dynamics and Orbit Minimum Equivalence -/

/-- Step-map identity: `TaoCollatz.col` equals `SolveCollatz.collatzStep` pointwise. -/
theorem col_eq_collatzStep (n : ℕ) : TaoCollatz.col n = SolveCollatz.collatzStep n := by
  unfold TaoCollatz.col SolveCollatz.collatzStep
  split_ifs <;> omega

/-- Iterate identity: `TaoCollatz.col^[k] n` equals `SolveCollatz.collatzIter k n`. -/
theorem col_iterate_eq_collatzIter (k n : ℕ) :
    TaoCollatz.col^[k] n = SolveCollatz.collatzIter k n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, col_eq_collatzStep]
    rfl

/-- Exact equivalence between `SolveCollatz.OrbitMinLe N B` and `TaoCollatz.colMin N ≤ B`. -/
theorem orbitMinLe_iff_colMin_le (N B : ℕ) :
    SolveCollatz.OrbitMinLe N B ↔ TaoCollatz.colMin N ≤ B := by
  constructor
  · rintro ⟨k, hk⟩
    refine le_trans (Nat.sInf_le ⟨k, rfl⟩) ?_
    dsimp only
    rw [col_iterate_eq_collatzIter]
    exact hk
  · intro hmin
    have hne : (Set.range fun k => TaoCollatz.col^[k] N).Nonempty := ⟨N, 0, rfl⟩
    obtain ⟨k, hk⟩ := Nat.sInf_mem hne
    refine ⟨k, ?_⟩
    rw [← col_iterate_eq_collatzIter]
    exact le_trans hk.le hmin

/-- Strict real upper bound on `colMin N` yields `SolveCollatz.OrbitMinLe N (f N)`. -/
theorem orbitMinLe_of_colMin_lt {f : ℕ → ℕ} {N : ℕ}
    (h : (TaoCollatz.colMin N : ℝ) < (f N : ℝ)) :
    SolveCollatz.OrbitMinLe N (f N) :=
  (orbitMinLe_iff_colMin_le N (f N)).mpr (le_of_lt (Nat.cast_lt.mp h))

/-! ### Step (b): Growth Predicate Equivalence -/

/-- `SolveCollatz.UnboundedBelow f` implies `Filter.Tendsto (fun N => (f N : ℝ)) atTop atTop`. -/
theorem tendsto_atTop_of_unboundedBelow {f : ℕ → ℕ} (hf : SolveCollatz.UnboundedBelow f) :
    Filter.Tendsto (fun N => (f N : ℝ)) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro b
  obtain ⟨B, hB⟩ := exists_nat_ge b
  obtain ⟨N₀, hN₀⟩ := hf B
  refine ⟨N₀, fun n hn => ?_⟩
  exact le_trans hB (Nat.cast_le.mpr (hN₀ n hn))

/-! ### Step (c): Logarithmic Density Equivalence -/

private theorem natSum1_eq_sum_Icc (N : ℕ) (g : ℕ → ℕ) :
    (SolveCollatz.natSum1 N g : ℝ) = ∑ n ∈ Finset.Icc 1 N, (g n : ℝ) := by
  induction N with
  | zero => simp [SolveCollatz.natSum1]
  | succ N ih =>
    rw [SolveCollatz.natSum1, Nat.cast_add, ih, Finset.sum_Icc_succ_top (by omega : 1 ≤ N + 1)]

/-- `((harmonicSumNum N : ℕ) : ℝ) = (natFact N : ℝ) * logSum Set.univ (Finset.Icc 1 N)`. -/
theorem harmonicSumNum_cast_eq (N : ℕ) :
    ((SolveCollatz.harmonicSumNum N : ℕ) : ℝ) =
      (SolveCollatz.natFact N : ℝ) * TaoCollatz.logSum Set.univ (Finset.Icc 1 N) := by
  unfold SolveCollatz.harmonicSumNum TaoCollatz.logSum
  rw [natSum1_eq_sum_Icc, Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [Finset.mem_Icc] at hn
  rw [ite_eq_left (Set.mem_univ n)]
  have hmul : (n : ℝ) * (SolveCollatz.harmonicWeight N n : ℝ) = (SolveCollatz.natFact N : ℝ) := by
    exact_mod_cast SolveCollatz.mul_harmonicWeight hn.1 hn.2
  have hn_pos : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hn_pos]
  linarith

/-- `((logExceptionalNum P N : ℕ) : ℝ) = (natFact N : ℝ) * logSum {n | ¬ P n} (Finset.Icc 1 N)`. -/
theorem logExceptionalNum_cast_eq (P : ℕ → Prop) (N : ℕ) :
    ((SolveCollatz.logExceptionalNum P N : ℕ) : ℝ) =
      (SolveCollatz.natFact N : ℝ) * TaoCollatz.logSum {n | ¬ P n} (Finset.Icc 1 N) := by
  unfold SolveCollatz.logExceptionalNum TaoCollatz.logSum
  rw [natSum1_eq_sum_Icc, Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [Finset.mem_Icc] at hn
  by_cases hPn : P n
  · have hnmem : n ∉ {n | ¬ P n} := fun h => h hPn
    rw [ite_eq_right (fun h => (@of_decide_eq_true _ (Classical.propDecidable _) h) hPn),
        ite_eq_right hnmem]
    simp
  · have hmem : n ∈ {n | ¬ P n} := hPn
    rw [ite_eq_left (@decide_eq_true _ (Classical.propDecidable _) hPn), ite_eq_left hmem]
    have hmul : (n : ℝ) * (SolveCollatz.harmonicWeight N n : ℝ) = (SolveCollatz.natFact N : ℝ) := by
      exact_mod_cast SolveCollatz.mul_harmonicWeight hn.1 hn.2
    have hn_pos : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hn_pos]
    linarith

private theorem logSum_pos_add_neg (P : ℕ → Prop) (R : Finset ℕ) :
    TaoCollatz.logSum {n | P n} R + TaoCollatz.logSum {n | ¬ P n} R =
      TaoCollatz.logSum Set.univ R := by
  unfold TaoCollatz.logSum
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  by_cases hPn : P n
  · have h1 : n ∈ {n | P n} := hPn
    have h2 : n ∉ {n | ¬ P n} := fun h => h hPn
    rw [ite_eq_left h1, ite_eq_right h2, ite_eq_left (Set.mem_univ n), add_zero]
  · have h1 : n ∉ {n | P n} := hPn
    have h2 : n ∈ {n | ¬ P n} := hPn
    rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left (Set.mem_univ n), zero_add]

private theorem logSum_univ_Icc_pos {N : ℕ} (hN : 1 ≤ N) :
    0 < TaoCollatz.logSum Set.univ (Finset.Icc 1 N) := by
  unfold TaoCollatz.logSum
  rw [Finset.sum_filter]
  refine Finset.sum_pos' (fun n _ => by split_ifs <;> positivity) ?_
  refine ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hN⟩, ?_⟩
  rw [ite_eq_left (Set.mem_univ 1)]
  norm_num

private theorem one_sub_logProb_eq (P : ℕ → Prop) {N : ℕ} (hN : 1 ≤ N) :
    1 - TaoCollatz.logProb {n | P n} (Finset.Icc 1 N) =
      ((SolveCollatz.logExceptionalNum P N : ℕ) : ℝ) /
        ((SolveCollatz.harmonicSumNum N : ℕ) : ℝ) := by
  have hsum_pos : 0 < TaoCollatz.logSum Set.univ (Finset.Icc 1 N) := logSum_univ_Icc_pos hN
  have hfact_pos : (0 : ℝ) < (SolveCollatz.natFact N : ℝ) :=
    Nat.cast_pos.mpr (SolveCollatz.natFact_pos N)
  have hadd := logSum_pos_add_neg P (Finset.Icc 1 N)
  unfold TaoCollatz.logProb
  rw [harmonicSumNum_cast_eq, logExceptionalNum_cast_eq]
  have h1 : 1 - TaoCollatz.logSum {n | P n} (Finset.Icc 1 N) /
        TaoCollatz.logSum Set.univ (Finset.Icc 1 N) =
      TaoCollatz.logSum {n | ¬ P n} (Finset.Icc 1 N) /
        TaoCollatz.logSum Set.univ (Finset.Icc 1 N) := by
    field_simp [hsum_pos.ne']
    linarith
  rw [h1]
  field_simp [hsum_pos.ne', hfact_pos.ne']

/-- Equivalence between `SolveCollatz.HasLogDensityOne P` and `TaoCollatz.AlmostAllPos P`. -/
theorem hasLogDensityOne_iff_almostAllPos (P : ℕ → Prop) :
    SolveCollatz.HasLogDensityOne P ↔ TaoCollatz.AlmostAllPos P := by
  constructor
  · intro hP
    change Filter.Tendsto (fun x => TaoCollatz.logProb {n | P n} (Finset.Icc 1 x))
      Filter.atTop (nhds 1)
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨D₀, hD₀⟩ := exists_nat_gt (1 / ε)
    have hD_pos_real : (0 : ℝ) < (D₀ : ℝ) := lt_trans (one_div_pos.mpr hε) hD₀
    have hD_pos : 0 < D₀ := by exact_mod_cast hD_pos_real
    obtain ⟨N₀, hN₀⟩ := hP D₀ hD_pos
    refine ⟨max N₀ 1, fun x hx => ?_⟩
    have hxN₀ : N₀ ≤ x := le_trans (le_max_left _ _) hx
    have hx1 : 1 ≤ x := le_trans (le_max_right _ _) hx
    have hharm_pos : (0 : ℝ) < ((SolveCollatz.harmonicSumNum x : ℕ) : ℝ) := by
      rw [harmonicSumNum_cast_eq]
      exact mul_pos (Nat.cast_pos.mpr (SolveCollatz.natFact_pos x)) (logSum_univ_Icc_pos hx1)
    have hlt_real : ((SolveCollatz.logExceptionalNum P x : ℕ) : ℝ) * (D₀ : ℝ) <
        ((SolveCollatz.harmonicSumNum x : ℕ) : ℝ) := by
      exact_mod_cast hN₀ x hxN₀
    have hdiv_lt : ((SolveCollatz.logExceptionalNum P x : ℕ) : ℝ) /
        ((SolveCollatz.harmonicSumNum x : ℕ) : ℝ) < 1 / (D₀ : ℝ) :=
      (div_lt_div_iff₀ hharm_pos hD_pos_real).mpr (by linarith)
    have h1_lt : 1 / (D₀ : ℝ) < ε := (one_div_lt hD_pos_real hε).mpr hD₀
    have hnonneg : 0 ≤ 1 - TaoCollatz.logProb {n | P n} (Finset.Icc 1 x) := by
      rw [one_sub_logProb_eq P hx1]
      positivity
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg hnonneg, one_sub_logProb_eq P hx1]
    exact lt_trans hdiv_lt h1_lt
  · intro hP D hD
    have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
    have heps : (0 : ℝ) < 1 / (D : ℝ) := one_div_pos.mpr hD_pos
    have htend : Filter.Tendsto (fun x => TaoCollatz.logProb {n | P n} (Finset.Icc 1 x))
        Filter.atTop (nhds 1) := hP
    rw [Metric.tendsto_atTop] at htend
    obtain ⟨N₁, hN₁⟩ := htend (1 / (D : ℝ)) heps
    refine ⟨max N₁ 1, fun N hN => ?_⟩
    have hN1 : N₁ ≤ N := le_trans (le_max_left _ _) hN
    have hNge1 : 1 ≤ N := le_trans (le_max_right _ _) hN
    have hdist : dist (TaoCollatz.logProb {n | P n} (Finset.Icc 1 N)) 1 < 1 / (D : ℝ) := hN₁ N hN1
    rw [Real.dist_eq, abs_sub_comm] at hdist
    have hsub_lt : 1 - TaoCollatz.logProb {n | P n} (Finset.Icc 1 N) < 1 / (D : ℝ) :=
      lt_of_le_of_lt (le_abs_self _) hdist
    rw [one_sub_logProb_eq P hNge1] at hsub_lt
    have hharm_pos : (0 : ℝ) < ((SolveCollatz.harmonicSumNum N : ℕ) : ℝ) := by
      rw [harmonicSumNum_cast_eq]
      exact mul_pos (Nat.cast_pos.mpr (SolveCollatz.natFact_pos N)) (logSum_univ_Icc_pos hNge1)
    have hmul : ((SolveCollatz.logExceptionalNum P N : ℕ) : ℝ) * (D : ℝ) <
        ((SolveCollatz.harmonicSumNum N : ℕ) : ℝ) := by
      have := (div_lt_div_iff₀ hharm_pos hD_pos).mp hsub_lt
      linarith
    exact_mod_cast hmul

/-- `TaoCollatz.AlmostAllPos P` implies `SolveCollatz.HasLogDensityOne P`. -/
theorem hasLogDensityOne_of_almostAllPos {P : ℕ → Prop} (hP : TaoCollatz.AlmostAllPos P) :
    SolveCollatz.HasLogDensityOne P :=
  (hasLogDensityOne_iff_almostAllPos P).mpr hP

/-! ### Main Unconditional Bridge Theorems (`BRIDGE-004`) -/

/-- **`BRIDGE-004` (`IMPORT-001`):** `SolveCollatz.TaoAlmostBoundedConjecture` proved
unconditionally in a single Lean kernel directly from `TaoCollatz.tao_collatz`. -/
theorem bridge_taoAlmostBounded : SolveCollatz.TaoAlmostBoundedConjecture := by
  intro f hf
  have htao : TaoCollatz.AlmostAllPos fun N => (TaoCollatz.colMin N : ℝ) < (f N : ℝ) :=
    TaoCollatz.tao_collatz (fun N => (f N : ℝ)) (tendsto_atTop_of_unboundedBelow hf)
  have hlog : SolveCollatz.HasLogDensityOne fun N => (TaoCollatz.colMin N : ℝ) < (f N : ℝ) :=
    hasLogDensityOne_of_almostAllPos htao
  exact SolveCollatz.hasLogDensityOne_mono (fun _ _ h => orbitMinLe_of_colMin_lt h) hlog

/-- **Unconditional `KNOWN-004` / Terras Corollary:** logarithmic density `1` of finite
Collatz stopping times (`HasFiniteStoppingTime`) via `bridge_taoAlmostBounded`. -/
theorem bridge_tao_log_density_finite_stopping :
    SolveCollatz.HasLogDensityOne SolveCollatz.HasFiniteStoppingTime :=
  SolveCollatz.tao_almost_bounded_implies_log_density_finite_stopping bridge_taoAlmostBounded

/-- **Unconditional `KNOWN-004` `bitLen` Corollary:** logarithmic density `1` of orbits
dropping below `bitLen n ≈ log₂ n` via `bridge_taoAlmostBounded`. -/
theorem bridge_tao_log_density_bitLen :
    SolveCollatz.HasLogDensityOne (fun n => SolveCollatz.OrbitMinLe n (SolveCollatz.bitLen n)) :=
  SolveCollatz.tao_almost_bounded_implies_log_density_bitLen bridge_taoAlmostBounded

/-- **Unconditional Quantitative Bridge (Tao 2019 Theorem 3.1):**
explicit exceptional-set logarithmic weight bound restated directly in terms of
`SolveCollatz.OrbitMinLe`, `SolveCollatz.logExceptionalNum`, and `SolveCollatz.harmonicSumNum`. -/
theorem bridge_tao_quantitative_orbitMinLe :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ N₀ x : ℕ, 2 ≤ N₀ → 2 ≤ x →
      ((SolveCollatz.logExceptionalNum (fun N => SolveCollatz.OrbitMinLe N N₀) x : ℕ) : ℝ) /
        ((SolveCollatz.harmonicSumNum x : ℕ) : ℝ) ≤ C / (Real.log N₀) ^ c := by
  obtain ⟨c, C, hc, hC, hbound⟩ := TaoCollatz.tao_collatz_quantitative
  refine ⟨c, C, hc, hC, fun N₀ x hN₀ hx => ?_⟩
  have heq : {N | SolveCollatz.OrbitMinLe N N₀} = {N | TaoCollatz.colMin N ≤ N₀} := by
    ext N
    exact orbitMinLe_iff_colMin_le N N₀
  have hprob := hbound N₀ x hN₀ hx
  rw [← heq] at hprob
  rw [← one_sub_logProb_eq (fun N => SolveCollatz.OrbitMinLe N N₀) (by omega : 1 ≤ x)]
  linarith

end SolveCollatz.Bridge
