/-
Copyright (c) 2026 The solve-collatz contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CollatzMCycles.Le91
import Collatz.Prove.Diophantine.MCircuit
import Collatz.Known.TerrasDensity

/-!
# `BRIDGE-002` (`MCYCLES-HAMSADE`): `IsMCircuitCycle` Elimination for `m ≤ 91` Given Barina `2^71`

This isolated Mathlib sub-package imports both:
* `CollatzMCycles.Le91` from `hamsade-google/collatz-mcycles-lean` (`7938ce2`), which proves
  `CollatzMCycles.not_isMCycle_of_le_91_of_barina`;
* `Collatz.Prove.Diophantine.MCircuit` and `Collatz.Known.TerrasDensity` from the pure-core
  `solve-collatz` library (`SolveCollatzCore`).

Combining them in a single Lean `v4.35.0` kernel proves
`SolveCollatz.Bridge.bridge_no_m_cycles_le_91`:
given `hBarina : ∀ n, 2 ≤ n → n < 2 ^ 71 → SolveCollatz.HasFiniteStoppingTime n`,
every `SolveCollatz.IsMCircuitCycle cs n` satisfies `91 < cs.length`.
-/

namespace SolveCollatz.Bridge

/-! ### 1. Step-Map & Stopping-Time Bridge (`hBarina` → `hB`) -/

private theorem collatzStep_eq (n : ℕ) :
    _root_.collatzStep n = SolveCollatz.collatzStep n := by
  unfold _root_.collatzStep SolveCollatz.collatzStep
  by_cases h : n % 2 = 0
  · simp [Nat.even_iff, h]
  · simp [Nat.even_iff, h]

private theorem collatzStep_iterate_eq (s n : ℕ) :
    _root_.collatzStep^[s] n = SolveCollatz.collatzIter s n := by
  induction s generalizing n with
  | zero => rfl
  | succ s ih =>
    rw [Function.iterate_succ_apply, collatzStep_eq]
    exact ih (SolveCollatz.collatzStep n)

private theorem reaches_one_lt_two_pow_71
    (hBarina : ∀ n, 2 ≤ n → n < 2 ^ 71 → SolveCollatz.HasFiniteStoppingTime n) :
    ∀ k : ℕ, 0 < k → k < 2 ^ 71 → ∃ s, _root_.collatzStep^[s] k = 1 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk_pos hk_lt
    rcases Nat.eq_or_lt_of_le hk_pos with rfl | hk2
    · exact ⟨0, rfl⟩
    · obtain ⟨t, _ht_pos, ht_lt⟩ := hBarina k hk2 hk_lt
      have hpos_next : 0 < SolveCollatz.collatzIter t k :=
        SolveCollatz.collatzIter_pos t hk_pos
      obtain ⟨s, hs⟩ := ih (SolveCollatz.collatzIter t k) ht_lt hpos_next (Nat.lt_trans ht_lt hk_lt)
      refine ⟨s + t, ?_⟩
      rw [Function.iterate_add_apply, collatzStep_iterate_eq t k, hs]

private theorem hB_of_hBarina
    (hBarina : ∀ n, 2 ≤ n → n < 2 ^ 71 → SolveCollatz.HasFiniteStoppingTime n) :
    ∀ k : ℕ, 0 < k → k ≤ 2 ^ 71 → ∃ s, _root_.collatzStep^[s] k = 1 := by
  intro k hk_pos hk_le
  rcases Nat.eq_or_lt_of_le hk_le with rfl | hk_lt
  · have hstep : _root_.collatzStep (2 ^ 71) = 2 ^ 70 := by
      have hev : Even (2 ^ 71) := ⟨2 ^ 70, by ring⟩
      have hpow : 2 ^ 71 = 2 * 2 ^ 70 := by
        rw [Nat.pow_succ, Nat.mul_comm]
      rw [_root_.collatzStep, ite_eq_left hev, hpow, Nat.mul_div_right _ (by decide)]
    have h70_pos : 0 < 2 ^ 70 := Nat.two_pow_pos 70
    have h70_lt : 2 ^ 70 < 2 ^ 71 := Nat.pow_lt_pow_right (by decide) (by decide)
    obtain ⟨s, hs⟩ := reaches_one_lt_two_pow_71 hBarina (2 ^ 70) h70_pos h70_lt
    refine ⟨s + 1, ?_⟩
    rw [Function.iterate_succ_apply, hstep]
    exact hs
  · exact reaches_one_lt_two_pow_71 hBarina k hk_pos hk_lt

/-! ### 2. Syracuse Orbit → `collatzShortcut` Period and Local-Minimum Count -/

private theorem iterate_collatzShortcut_mul_two_pow_sub (m e r : ℕ) (hr : r ≤ e) :
    _root_.collatzShortcut^[r] (m * 2 ^ e) = m * 2 ^ (e - r) := by
  induction r generalizing e with
  | zero => simp
  | succ r ih =>
    cases e with
    | zero => omega
    | succ e =>
      have heven : Even (m * 2 ^ (e + 1)) := by
        refine ⟨m * 2 ^ e, ?_⟩
        rw [Nat.pow_succ]
        ring
      have hstep : _root_.collatzShortcut (m * 2 ^ (e + 1)) = m * 2 ^ e := by
        rw [CollatzMCycles.collatzShortcut_of_even heven, Nat.pow_succ, ← Nat.mul_assoc,
          Nat.mul_div_cancel _ (by decide)]
      rw [Function.iterate_succ_apply, hstep, ih e (by omega)]
      simp only [Nat.succ_sub_succ_eq_sub]

private theorem iterate_collatzShortcut_syracuseStep {x : ℕ} (hx : x % 2 = 1) :
    _root_.collatzShortcut^[SolveCollatz.syracuseVal x] x = SolveCollatz.syracuseStep x ∧
      ∀ j, 1 ≤ j → j < SolveCollatz.syracuseVal x →
        Even (_root_.collatzShortcut^[j] x) := by
  have hval_pos : 0 < SolveCollatz.syracuseVal x := SolveCollatz.syracuseVal_pos hx
  have hodd : Odd x := Nat.odd_iff.mpr hx
  have hmul : 2 ^ SolveCollatz.syracuseVal x * SolveCollatz.syracuseStep x = 3 * x + 1 :=
    SolveCollatz.two_pow_mul_syracuseStep x
  have hfirst : _root_.collatzShortcut x =
      SolveCollatz.syracuseStep x * 2 ^ (SolveCollatz.syracuseVal x - 1) := by
    rw [CollatzMCycles.collatzShortcut_of_odd hodd]
    have hpow : 2 ^ SolveCollatz.syracuseVal x = 2 * 2 ^ (SolveCollatz.syracuseVal x - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hval_pos, Nat.pow_succ, Nat.mul_comm]
    rw [← hmul, hpow, Nat.mul_assoc, Nat.mul_div_cancel_left _ (by decide), Nat.mul_comm]
  have hiter : ∀ j, 1 ≤ j → j ≤ SolveCollatz.syracuseVal x →
      _root_.collatzShortcut^[j] x =
        SolveCollatz.syracuseStep x * 2 ^ (SolveCollatz.syracuseVal x - j) := by
    intro j hj1 hjle
    obtain ⟨r, rfl⟩ : ∃ r, j = r + 1 := ⟨j - 1, by omega⟩
    rw [Function.iterate_succ_apply, hfirst,
      iterate_collatzShortcut_mul_two_pow_sub _ _ r (by omega)]
    have hsub : SolveCollatz.syracuseVal x - 1 - r = SolveCollatz.syracuseVal x - (r + 1) := by omega
    rw [hsub]
  refine ⟨?_, ?_⟩
  · rw [hiter (SolveCollatz.syracuseVal x) hval_pos (Nat.le_refl _), Nat.sub_self, Nat.pow_zero,
      Nat.mul_one]
  · intro j hj1 hjlt
    rw [hiter j hj1 (Nat.le_of_lt hjlt)]
    have hsub : 1 ≤ SolveCollatz.syracuseVal x - j := by omega
    have hpow : 2 ^ (SolveCollatz.syracuseVal x - j) =
        2 ^ (SolveCollatz.syracuseVal x - j - 1) * 2 := by
      conv_lhs => rw [← Nat.sub_add_cancel hsub, Nat.pow_succ]
    rw [hpow, ← Nat.mul_assoc]
    exact ⟨SolveCollatz.syracuseStep x * 2 ^ (SolveCollatz.syracuseVal x - j - 1), by ring⟩

private def countGe2 : List ℕ → ℕ
  | [] => 0
  | e :: es => (if 2 ≤ e then 1 else 0) + countGe2 es

private theorem countGe2_append (u v : List ℕ) :
    countGe2 (u ++ v) = countGe2 u + countGe2 v := by
  induction u with
  | nil => simp [countGe2]
  | cons e es ih => simp [countGe2, ih, Nat.add_assoc]

private theorem countGe2_oneCircuitVec {m e : ℕ} (he : 2 ≤ e) :
    countGe2 (SolveCollatz.oneCircuitVec m e) = 1 := by
  unfold SolveCollatz.oneCircuitVec
  rw [countGe2_append]
  have hrep : countGe2 (List.replicate m 1) = 0 := by
    induction m with
    | zero => rfl
    | succ m ih => simp [List.replicate_succ, countGe2, ih]
  rw [hrep]
  simp [countGe2, he]

private theorem countGe2_mCircuitVec {cs : List (ℕ × ℕ)} (hcan : ∀ p ∈ cs, 1 ≤ p.1 ∧ 2 ≤ p.2) :
    countGe2 (SolveCollatz.mCircuitVec cs) = cs.length := by
  induction cs with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨k, e⟩
    have he : 2 ≤ e := (hcan (k, e) (by simp)).2
    have hrest : ∀ q ∈ rest, 1 ≤ q.1 ∧ 2 ≤ q.2 := fun q hq => hcan q (by simp [hq])
    rw [SolveCollatz.mCircuitVec, countGe2_append, countGe2_oneCircuitVec he, ih hrest]
    simp [Nat.add_comm]

private theorem iterate_collatzShortcut_syracuseIter (k : ℕ) {x : ℕ} (hx : x % 2 = 1) :
    _root_.collatzShortcut^[SolveCollatz.syracuseTotalVal k x] x = SolveCollatz.syracuseIter k x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    simp only [SolveCollatz.syracuseTotalVal, SolveCollatz.syracuseIter]
    rw [Nat.add_comm, Function.iterate_add_apply,
      (iterate_collatzShortcut_syracuseStep hx).1]
    exact ih (SolveCollatz.syracuseStep_odd x)

private theorem card_valleys_syracuseIter (k : ℕ) {x : ℕ} (hx : x % 2 = 1) :
    ((Finset.range (SolveCollatz.syracuseTotalVal k x)).filter
        (fun i => Even (_root_.collatzShortcut^[i] x) ∧ Odd (_root_.collatzShortcut^[i + 1] x))).card =
      countGe2 (SolveCollatz.syracuseValVec k x) := by
  classical
  induction k generalizing x with
  | zero =>
    simp only [SolveCollatz.syracuseTotalVal, Finset.range_zero, Finset.filter_empty,
      Finset.card_empty, SolveCollatz.syracuseValVec, countGe2]
  | succ k ih =>
    set e := SolveCollatz.syracuseVal x
    set x' := SolveCollatz.syracuseStep x
    set S' := SolveCollatz.syracuseTotalVal k x'
    have he_pos : 1 ≤ e := SolveCollatz.syracuseVal_pos hx
    have hx'_odd : x' % 2 = 1 := SolveCollatz.syracuseStep_odd x
    obtain ⟨hstep_e, heven_mid⟩ := iterate_collatzShortcut_syracuseStep hx
    simp only [SolveCollatz.syracuseTotalVal, SolveCollatz.syracuseValVec, countGe2]
    rw [Finset.card_filter, Finset.sum_range_add]
    have htail :
        (∑ j ∈ Finset.range S',
            if Even (_root_.collatzShortcut^[e + j] x) ∧
                Odd (_root_.collatzShortcut^[e + j + 1] x)
            then 1 else 0) =
          countGe2 (SolveCollatz.syracuseValVec k x') := by
      have hcongr :
          (∑ j ∈ Finset.range S',
              if Even (_root_.collatzShortcut^[e + j] x) ∧
                  Odd (_root_.collatzShortcut^[e + j + 1] x)
              then 1 else 0) =
            ∑ j ∈ Finset.range S',
              if Even (_root_.collatzShortcut^[j] x') ∧
                  Odd (_root_.collatzShortcut^[j + 1] x')
              then 1 else 0 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have h1 : _root_.collatzShortcut^[e + j] x = _root_.collatzShortcut^[j] x' := by
          rw [Nat.add_comm e j, Function.iterate_add_apply, hstep_e]
        have h2 : _root_.collatzShortcut^[e + j + 1] x = _root_.collatzShortcut^[j + 1] x' := by
          rw [show e + j + 1 = (j + 1) + e by omega, Function.iterate_add_apply, hstep_e]
        simp only [h1, h2]
      rw [hcongr, ← Finset.card_filter]
      exact ih hx'_odd
    have hhead :
        (∑ i ∈ Finset.range e,
            if Even (_root_.collatzShortcut^[i] x) ∧
                Odd (_root_.collatzShortcut^[i + 1] x)
            then 1 else 0) =
          if 2 ≤ e then 1 else 0 := by
      by_cases he2 : 2 ≤ e
      · rw [ite_eq_left he2]
        rw [Finset.sum_eq_single (e - 1)]
        · have he1 : Even (_root_.collatzShortcut^[e - 1] x) :=
            heven_mid (e - 1) (by omega) (by omega)
          have he2' : Odd (_root_.collatzShortcut^[e - 1 + 1] x) := by
            rw [Nat.sub_add_cancel he_pos, hstep_e]
            exact Nat.odd_iff.mpr hx'_odd
          exact ite_eq_left ⟨he1, he2'⟩
        · intro i hi hne
          rw [Finset.mem_range] at hi
          rcases Nat.eq_zero_or_pos i with rfl | hi_pos
          · have hnot : ¬ Even (_root_.collatzShortcut^[0] x) := by
              simpa [Nat.not_even_iff_odd] using Nat.odd_iff.mpr hx
            exact ite_eq_right (fun ⟨h, _⟩ => hnot h)
          · have heven_next : Even (_root_.collatzShortcut^[i + 1] x) :=
              heven_mid (i + 1) (by omega) (by omega)
            have hnot : ¬ Odd (_root_.collatzShortcut^[i + 1] x) :=
              Nat.not_odd_iff_even.mpr heven_next
            exact ite_eq_right (fun ⟨_, h⟩ => hnot h)
        · intro hmem
          exfalso
          apply hmem
          rw [Finset.mem_range]
          omega
      · have he1 : e = 1 := by omega
        rw [ite_eq_right he2, he1, Finset.range_one, Finset.sum_singleton]
        have hnot : ¬ Even (_root_.collatzShortcut^[0] x) := by
          simpa [Nat.not_even_iff_odd] using Nat.odd_iff.mpr hx
        exact ite_eq_right (fun ⟨h, _⟩ => hnot h)
    rw [hhead, htail]

/-! ### 3. Minimal-Period Projection (`Nodup`, `p ∣ mCircuitS cs`, `1 ≤ m₀ ≤ cs.length`) -/

private theorem nodup_of_minimal_period {n p : ℕ}
    (hp_per : _root_.collatzShortcut^[p] n = n)
    (hp_min : ∀ q, 0 < q → q < p → _root_.collatzShortcut^[q] n ≠ n) :
    ((List.range p).map (_root_.collatzShortcut^[·] n)).Nodup := by
  rw [List.nodup_map_iff_inj_on List.nodup_range]
  intro i hi j hj hij
  rw [List.mem_range] at hi hj
  wlog hij_le : i ≤ j generalizing i j
  · exact (this j hj i hi hij.symm (Nat.le_of_not_le hij_le)).symm
  rcases Nat.eq_or_lt_of_le hij_le with rfl | hij_lt
  · rfl
  · exfalso
    have hdiff_pos : 0 < j - i := by omega
    have hdiff_lt : j - i < p := by omega
    have hleft : _root_.collatzShortcut^[p - i] (_root_.collatzShortcut^[i] n) = n := by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel (Nat.le_of_lt hi), hp_per]
    have hright : _root_.collatzShortcut^[p - i] (_root_.collatzShortcut^[j] n) =
        _root_.collatzShortcut^[j - i] n := by
      rw [← Function.iterate_add_apply,
        show (p - i) + j = (j - i) + p by omega,
        Function.iterate_add_apply, hp_per]
    have hcon : _root_.collatzShortcut^[j - i] n = n := by
      rw [← hright, ← hij, hleft]
    exact hp_min (j - i) hdiff_pos hdiff_lt hcon

private theorem mCircuitS_pos {cs : List (ℕ × ℕ)} (hne : cs ≠ [])
    (hcan : ∀ p ∈ cs, 1 ≤ p.1 ∧ 2 ≤ p.2) : 0 < SolveCollatz.mCircuitS cs := by
  cases cs with
  | nil => exact absurd rfl hne
  | cons p rest =>
    rcases p with ⟨k, e⟩
    have hke := hcan (k, e) (by simp)
    simp only [SolveCollatz.mCircuitS]
    omega

private theorem card_localMin_mul_period {n p q : ℕ}
    (hp_per : _root_.collatzShortcut^[p] n = n) :
    ((Finset.range (p * q)).filter fun i =>
        _root_.collatzShortcut^[i + 1] n < _root_.collatzShortcut^[i] n ∧
        _root_.collatzShortcut^[i + 1] n < _root_.collatzShortcut^[i + 2] n).card =
      q * ((Finset.range p).filter fun i =>
        _root_.collatzShortcut^[i + 1] n < _root_.collatzShortcut^[i] n ∧
        _root_.collatzShortcut^[i + 1] n < _root_.collatzShortcut^[i + 2] n).card := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, Finset.card_filter, Finset.sum_range_add, ← Finset.card_filter, ih]
    have hshift :
        (∑ i ∈ Finset.range p,
            if _root_.collatzShortcut^[p * q + i + 1] n < _root_.collatzShortcut^[p * q + i] n ∧
                _root_.collatzShortcut^[p * q + i + 1] n < _root_.collatzShortcut^[p * q + i + 2] n
            then 1 else 0) =
          ((Finset.range p).filter fun i =>
            _root_.collatzShortcut^[i + 1] n < _root_.collatzShortcut^[i] n ∧
            _root_.collatzShortcut^[i + 1] n < _root_.collatzShortcut^[i + 2] n).card := by
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h0 : _root_.collatzShortcut^[p * q + i] n = _root_.collatzShortcut^[i] n := by
        rw [Nat.add_comm]
        exact CollatzMCycles.iterate_add_mul_period hp_per i q
      have h1 : _root_.collatzShortcut^[p * q + i + 1] n = _root_.collatzShortcut^[i + 1] n := by
        rw [show p * q + i + 1 = (i + 1) + p * q by omega]
        exact CollatzMCycles.iterate_add_mul_period hp_per (i + 1) q
      have h2 : _root_.collatzShortcut^[p * q + i + 2] n = _root_.collatzShortcut^[i + 2] n := by
        rw [show p * q + i + 2 = (i + 2) + p * q by omega]
        exact CollatzMCycles.iterate_add_mul_period hp_per (i + 2) q
      simp only [h0, h1, h2]
    rw [hshift, Nat.succ_mul]

/-- **`BRIDGE-002` (`MCYCLES-HAMSADE`):** No non-trivial `m`-circuit Collatz cycle exists for
`m ≤ 91`, conditional only on Barina's `2^71` finite-stopping-time verification `hBarina`. -/
theorem bridge_no_m_cycles_le_91
    (hBarina : ∀ n, 2 ≤ n → n < 2 ^ 71 → SolveCollatz.HasFiniteStoppingTime n) :
    ∀ cs n, SolveCollatz.IsMCircuitCycle cs n → 91 < cs.length := by
  intro cs n hcyc
  by_contra hle
  have hcs_le : cs.length ≤ 91 := Nat.le_of_not_lt hle
  have hn3 : 2 < n := hcyc.three_le_n
  have hn_pos : 0 < n := by omega
  have hn_odd : n % 2 = 1 := hcyc.odd
  set P := SolveCollatz.mCircuitS cs
  have hP_pos : 0 < P := mCircuitS_pos hcyc.cs_nonempty hcyc.canonical
  have hP_per : _root_.collatzShortcut^[P] n = n := by
    dsimp only [P]
    rw [← hcyc.totalVal_eq, iterate_collatzShortcut_syracuseIter (SolveCollatz.mCircuitK cs) hn_odd,
      hcyc.period_eq]
  have hP_card :
      ((Finset.range P).filter fun i =>
          _root_.collatzShortcut^[i + 1] n < _root_.collatzShortcut^[i] n ∧
          _root_.collatzShortcut^[i + 1] n < _root_.collatzShortcut^[i + 2] n).card =
        cs.length := by
    have hcongr :
        ((Finset.range P).filter fun i =>
            _root_.collatzShortcut^[i + 1] n < _root_.collatzShortcut^[i] n ∧
            _root_.collatzShortcut^[i + 1] n < _root_.collatzShortcut^[i + 2] n) =
          (Finset.range P).filter fun i =>
            Even (_root_.collatzShortcut^[i] n) ∧ Odd (_root_.collatzShortcut^[i + 1] n) := by
      refine Finset.filter_congr fun i _ => CollatzMCycles.localMin_iff hn_pos i
    rw [hcongr]
    dsimp only [P]
    rw [← hcyc.totalVal_eq, card_valleys_syracuseIter (SolveCollatz.mCircuitK cs) hn_odd,
      hcyc.valVec_eq, countGe2_mCircuitVec hcyc.canonical]
  have hp_ex : ∃ p, 0 < p ∧ _root_.collatzShortcut^[p] n = n := ⟨P, hP_pos, hP_per⟩
  let p := Nat.find hp_ex
  have hp_spec : 0 < p ∧ _root_.collatzShortcut^[p] n = n := Nat.find_spec hp_ex
  have hp_pos : 0 < p := hp_spec.1
  have hp_per : _root_.collatzShortcut^[p] n = n := hp_spec.2
  have hp_min : ∀ q, 0 < q → q < p → _root_.collatzShortcut^[q] n ≠ n := by
    intro q hq_pos hq_lt heq
    exact Nat.find_min hp_ex hq_lt ⟨hq_pos, heq⟩
  have hnodup : ((List.range p).map (_root_.collatzShortcut^[·] n)).Nodup :=
    nodup_of_minimal_period hp_per hp_min
  have hrem : P % p = 0 := by
    by_contra hne
    have hmod_pos : 0 < P % p := Nat.pos_of_ne_zero hne
    have hmod_lt : P % p < p := Nat.mod_lt P hp_pos
    have hmod_eq : _root_.collatzShortcut^[P % p] n = n := by
      rw [← CollatzMCycles.iterate_mod_period hp_per P, hP_per]
    exact hp_min (P % p) hmod_pos hmod_lt hmod_eq
  let q := P / p
  have hPq : P = p * q := by
    have h := Nat.div_add_mod P p
    rw [hrem, Nat.add_zero] at h
    exact h.symm
  have hq_pos : 1 ≤ q := Nat.pos_of_ne_zero fun hq0 => by
    rw [hq0, Nat.mul_zero] at hPq
    exact Nat.ne_of_gt hP_pos hPq
  let m₀ :=
    ((Finset.range p).filter fun i =>
      _root_.collatzShortcut^[i + 1] n < _root_.collatzShortcut^[i] n ∧
      _root_.collatzShortcut^[i + 1] n < _root_.collatzShortcut^[i + 2] n).card
  have hm₀_cycle : _root_.IsMCycle m₀ n := ⟨hn_pos, p, hp_pos, hp_per, hnodup, rfl⟩
  have hmul_card : cs.length = q * m₀ := by
    rw [← hP_card, hPq, card_localMin_mul_period hp_per]
  have hm₀_le : m₀ ≤ cs.length := by
    calc m₀ = 1 * m₀ := (Nat.one_mul m₀).symm
      _ ≤ q * m₀ := Nat.mul_le_mul_right m₀ hq_pos
      _ = cs.length := hmul_card.symm
  exact CollatzMCycles.not_isMCycle_of_le_91_of_barina
    (hB_of_hBarina hBarina) m₀ n (Nat.le_trans hm₀_le hcs_le) hn3 hm₀_cycle

end SolveCollatz.Bridge
