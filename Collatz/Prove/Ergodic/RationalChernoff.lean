/-
Copyright (c) 2026 The solve-collatz contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Collatz.Known.CycleLengthBounds
public import Collatz.Prove.Ergodic.SharperChernoff

/-!
# Chernoff weights at a rational `s = n/m`: exponent `1082/1139` (`TERRAS-EXP`)

`SharperChernoff.lean` bounds the number of bad parity vectors with the weight
`a^(k-c) b^c` where `b/a ≥ √3`, that is `t = 3^s` with `s = 1/2`. Its exponent can never go
below `log2 (1 + √3) - 1/2 ≈ 0.9499843`. The best single-horizon weight has
`t = α / (1 - α)` with `α = log_3 2`, so `s ≈ 0.48808`, and reaches `H_2(α) ≈ 0.9499555`.

This file allows any rational `s = n/m`: the pair `(a, b)` only has to satisfy
`3^n a^m ≤ b^m`. A vector of length `k = m j + 1` that fails to drop has `2^(m j) < 3^c`,
so `(a^k 2^(n j))^m ≤ (a^(k-c) b^c)^m` and Markov's inequality gives
`badStrictCount (m j + 1) * a^(m j + 1) * 2^(n j) ≤ (a + b)^(m j + 1)`.
Shells `[2^(m j + 1), 2^(m j + m + 1))` of `m` bits then turn this into a power-saving bound,
as the 2-bit shells do for `s = 1/2`.

With `s = 21/43` and `(a, b) = (914, 1563)` the method allows exponents down to `0.9499558`,
within `3e-7` of `H_2(log_3 2)`; we prove `1082/1139 ≈ 0.9499561`, the fraction with the
smallest denominator in that window. The final inequality compares numbers of about
`552,000` bits, checked by `decide` on `fastPow`. The single-horizon ceiling
(`terras_chernoff_tightness`) still holds: this closes the gap to it, not more.
-/

@[expose] public section

namespace SolveCollatz

private theorem rc_dec_true {P : Prop} (h : P) : @decide P (Classical.propDecidable P) = true :=
  @decide_eq_true P (Classical.propDecidable P) h
private theorem rc_of_dec_true {P : Prop} (h : @decide P (Classical.propDecidable P) = true) :
    P :=
  @of_decide_eq_true P (Classical.propDecidable P) h

private theorem rc_listSum_markov {α : Type} (p : α → Bool) (f : α → Nat) (T : Nat)
    (l : List α) (hle : ∀ x : α, x ∈ l → p x = true → T ≤ f x) :
    (l.filter p).length * T ≤ listSum f l := by
  induction l with
  | nil => simp [listSum]
  | cons x xs ih =>
    have hih := ih (fun y hy => hle y (List.mem_cons_of_mem x hy))
    cases hp : p x
    · simp only [List.filter, hp, listSum]; omega
    · have hx : T ≤ f x := hle x List.mem_cons_self hp
      simp only [List.filter, hp, listSum, List.length_cons, Nat.succ_mul]; omega

/-! ### 1. The Chernoff bound at `s = n/m` -/

/-- The `m`-th power of the weight of a vector with `c` ones dominates `3^(n c) a^(m k)`
when `3^n a^m ≤ b^m`. -/
theorem cherWeight_pow_ge {a b m n k c : Nat} (hab : 3 ^ n * a ^ m ≤ b ^ m) (hc : c ≤ k) :
    3 ^ (n * c) * a ^ (m * k) ≤ (a ^ (k - c) * b ^ c) ^ m := by
  have hpow : (3 ^ n * a ^ m) ^ c ≤ (b ^ m) ^ c := Nat.pow_le_pow_left hab c
  have hl : (3 ^ n * a ^ m) ^ c = 3 ^ (n * c) * a ^ (m * c) := by
    rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul]
  have hr : (a ^ (k - c) * b ^ c) ^ m = a ^ (m * (k - c)) * (b ^ m) ^ c := by
    rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm (k - c) m,
      Nat.mul_comm c m]
  have hk : a ^ (m * k) = a ^ (m * (k - c)) * a ^ (m * c) := by
    rw [← Nat.pow_add, ← Nat.mul_add, Nat.sub_add_cancel hc]
  rw [hr, hk]
  calc 3 ^ (n * c) * (a ^ (m * (k - c)) * a ^ (m * c))
      = a ^ (m * (k - c)) * (3 ^ (n * c) * a ^ (m * c)) := by ac_rfl
    _ ≤ a ^ (m * (k - c)) * (b ^ m) ^ c := Nat.mul_le_mul_left _ (hl ▸ hpow)

/-- **Chernoff bound at `s = n/m`:** if `0 < m` and `3^n a^m ≤ b^m`, then the number of
parity vectors of length `m j + 1` with `2^(m j + 1) < 2 * 3^c` satisfies
`badStrictCount (m j + 1) * (a^(m j + 1) * 2^(n j)) ≤ (a + b)^(m j + 1)`. -/
theorem badStrictCount_chernoff_rat {a b m n : Nat} (hm : 0 < m)
    (hab : 3 ^ n * a ^ m ≤ b ^ m) (j : Nat) :
    badStrictCount (m * j + 1) * (a ^ (m * j + 1) * 2 ^ (n * j)) ≤ (a + b) ^ (m * j + 1) := by
  rw [badStrictCount_eq_filter_allBitVecs, ← cherWeight_allBitVecs_sum]
  refine rc_listSum_markov _ _ _ _ (fun v hv hp => ?_)
  have hc : countOnes v ≤ m * j + 1 :=
    (mem_allBitVecs_iff (m * j + 1) v).mp hv ▸ countOnes_le_length v
  have hlt : 2 ^ (m * j + 1) < 2 * 3 ^ countOnes v := of_decide_eq_true hp
  have h3 : 2 ^ (m * j) ≤ 3 ^ countOnes v := by rw [Nat.pow_succ] at hlt; omega
  have hT : (a ^ (m * j + 1) * 2 ^ (n * j)) ^ m ≤
      3 ^ (n * countOnes v) * a ^ (m * (m * j + 1)) := by
    have h2 : (2 ^ (n * j)) ^ m = (2 ^ (m * j)) ^ n := by
      rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_assoc, Nat.mul_comm j m, Nat.mul_comm n]
    have h3n : (2 ^ (m * j)) ^ n ≤ 3 ^ (n * countOnes v) := by
      calc (2 ^ (m * j)) ^ n ≤ (3 ^ countOnes v) ^ n := Nat.pow_le_pow_left h3 n
        _ = 3 ^ (n * countOnes v) := by rw [← Nat.pow_mul, Nat.mul_comm]
    rw [Nat.mul_pow, h2, ← Nat.pow_mul, Nat.mul_comm (m * j + 1) m, Nat.mul_comm]
    exact Nat.mul_le_mul_right _ h3n
  exact (Nat.pow_le_pow_iff_left (Nat.pos_iff_ne_zero.mp hm)).mp
    (Nat.le_trans hT (cherWeight_pow_ge hab hc))

/-! ### 2. Shells of `m` bits -/

private theorem rc_countLt_badStrictResidue_mod_eq (k : Nat) :
    countLt (fun n => badStrictResidue k (n % 2 ^ k)) (2 ^ k) = badStrictCount k :=
  Nat.le_antisymm
    (countLt_mono_pred (2 ^ k) (fun _ hi h => by rw [Nat.mod_eq_of_lt hi] at h; exact h))
    (countLt_mono_pred (2 ^ k) (fun _ hi h => by rw [Nat.mod_eq_of_lt hi]; exact h))

/-- In the block `[2^k, 2^k + F * 2^k)`, at most `F * badStrictCount k` numbers lack a finite
stopping time: the others have a residue mod `2^k` that drops
(`terras_lt_of_two_mul_three_pow_le`). -/
theorem shell_count_le_badStrictCount (k F : Nat) :
    countLt (fun i => @decide (¬ HasFiniteStoppingTime (2 ^ k + i)) (Classical.propDecidable _))
      (F * 2 ^ k) ≤ F * badStrictCount k := by
  have hmono : countLt (fun i => @decide (¬ HasFiniteStoppingTime (2 ^ k + i))
      (Classical.propDecidable _)) (F * 2 ^ k) ≤
      countLt (fun i => badStrictResidue k ((2 ^ k + i) % 2 ^ k)) (F * 2 ^ k) := by
    refine countLt_mono_pred _ (fun i _ hi => ?_)
    have hnot : ¬ HasFiniteStoppingTime (2 ^ k + i) := rc_of_dec_true hi
    by_cases hbad : badStrictResidue k ((2 ^ k + i) % 2 ^ k) = true
    · exact hbad
    · exfalso
      have hlow : 2 * 3 ^ countOnes (terrasParityVec k ((2 ^ k + i) % 2 ^ k)) ≤ 2 ^ k :=
        Nat.le_of_not_lt (fun hlt => absurd (decide_eq_true hlt) hbad)
      exact hnot (terras_lt_of_two_mul_three_pow_le (by omega : 2 ^ k ≤ 2 ^ k + i) hlow).2.2
  have hper := countLt_mul_periodic (fun n => badStrictResidue k (n % 2 ^ k)) (2 ^ k) F
    (badStrictResidue_mod_periodic k)
  rw [Nat.mul_comm (2 ^ k) F] at hper
  have hsh := countLt_periodic_shift (fun n => badStrictResidue k (n % 2 ^ k)) (F * 2 ^ k)
    (2 ^ k) (fun i => by
      rw [show i + F * 2 ^ k = i + 2 ^ k * F by rw [Nat.mul_comm], Nat.add_mul_mod_self_left])
  rw [hsh, hper, rc_countLt_badStrictResidue_mod_eq k, Nat.mul_comm _ F] at hmono
  exact hmono

/-- Bad residues summed over the first `J` shells of `m` bits:
`∑_{j < J} badStrictCount (m j + 1)`. -/
def ratShellBadSum (m : Nat) : Nat → Nat
  | 0 => 0
  | J + 1 => ratShellBadSum m J + badStrictCount (m * J + 1)

/-- **Shell decomposition:** below `2^(m J + 1)`, at most `2 + (2^m - 1) * ratShellBadSum m J`
numbers lack a finite stopping time. -/
theorem rat_prefix_count_le (m J : Nat) :
    countLt (fun n => @decide (¬ HasFiniteStoppingTime n) (Classical.propDecidable _))
      (2 ^ (m * J + 1)) ≤ 2 + (2 ^ m - 1) * ratShellBadSum m J := by
  induction J with
  | zero =>
    simp only [Nat.mul_zero, Nat.zero_add, Nat.pow_one, ratShellBadSum]
    exact Nat.le_trans (countLt_le _ 2) (Nat.le_add_right 2 _)
  | succ J ih =>
    have hsplit : 2 ^ (m * (J + 1) + 1) =
        2 ^ (m * J + 1) + (2 ^ m - 1) * 2 ^ (m * J + 1) := by
      have h1 : 2 ^ (m * (J + 1) + 1) = 2 ^ m * 2 ^ (m * J + 1) := by
        rw [← Nat.pow_add, Nat.mul_succ, Nat.add_comm (m * J) m, Nat.add_assoc]
      have h2 := Nat.mul_le_mul_right (2 ^ (m * J + 1)) (Nat.one_le_two_pow (n := m))
      rw [h1, Nat.sub_mul, Nat.one_mul]
      omega
    rw [hsplit, countLt_add]
    have htail := shell_count_le_badStrictCount (m * J + 1) (2 ^ m - 1)
    simp only [ratShellBadSum, Nat.mul_add]
    omega

/-- **Geometric shell sum:** if `3^n a^m ≤ b^m` and `2 a^m 2^n ≤ (a + b)^m`, then
`ratShellBadSum m J * a * (a^m 2^n)^J ≤ (a + b) * ((a + b)^m)^J`. -/
theorem ratShellBadSum_bound {a b m n : Nat} (hm : 0 < m) (hab : 3 ^ n * a ^ m ≤ b ^ m)
    (hgeo : 2 * (a ^ m * 2 ^ n) ≤ (a + b) ^ m) (J : Nat) :
    ratShellBadSum m J * a * (a ^ m * 2 ^ n) ^ J ≤ (a + b) * ((a + b) ^ m) ^ J := by
  induction J with
  | zero => simp [ratShellBadSum]
  | succ J ih =>
    have hc := badStrictCount_chernoff_rat hm hab J
    have hl : a ^ (m * J + 1) * 2 ^ (n * J) = a * (a ^ m * 2 ^ n) ^ J := by
      rw [Nat.pow_succ, Nat.mul_pow, Nat.pow_mul, Nat.pow_mul]; ac_rfl
    have hr : (a + b) ^ (m * J + 1) = (a + b) * ((a + b) ^ m) ^ J := by
      rw [← Nat.pow_mul, Nat.pow_succ, Nat.mul_comm]
    rw [hl, hr] at hc
    generalize a ^ m * 2 ^ n = Y at *
    generalize (a + b) ^ m = X at *
    simp only [ratShellBadSum, Nat.add_mul, Nat.pow_succ]
    calc ratShellBadSum m J * a * (Y ^ J * Y) + badStrictCount (m * J + 1) * a * (Y ^ J * Y)
        = (ratShellBadSum m J * a * Y ^ J) * Y +
            (badStrictCount (m * J + 1) * (a * Y ^ J)) * Y := by ac_rfl
      _ ≤ ((a + b) * X ^ J) * Y + ((a + b) * X ^ J) * Y :=
          Nat.add_le_add (Nat.mul_le_mul_right Y ih) (Nat.mul_le_mul_right Y hc)
      _ = ((a + b) * X ^ J) * (2 * Y) := by rw [Nat.two_mul, Nat.mul_add]
      _ ≤ ((a + b) * X ^ J) * X := Nat.mul_le_mul_left _ hgeo
      _ = a * (X ^ J * X) + b * (X ^ J * X) := by rw [Nat.mul_assoc, Nat.add_mul]

/-! ### 3. Power-saving lift -/

/-- **Prefix count:** if `N + 1 ≤ 2^(m J + 1)`, the `n ≤ N` without finite stopping time satisfy
`count * a * (a^m 2^n)^J ≤ (2 a + (2^m - 1)(a + b)) * ((a + b)^m)^J`. -/
theorem rat_exceptional_count_le {a b m n N J : Nat} (hm : 0 < m)
    (hab : 3 ^ n * a ^ m ≤ b ^ m) (hgeo : 2 * (a ^ m * 2 ^ n) ≤ (a + b) ^ m)
    (hNJ : N + 1 ≤ 2 ^ (m * J + 1)) :
    natExceptionalCount HasFiniteStoppingTime N * a * (a ^ m * 2 ^ n) ^ J ≤
      (2 * a + (2 ^ m - 1) * (a + b)) * ((a + b) ^ m) ^ J := by
  have hcnt : natExceptionalCount HasFiniteStoppingTime N ≤
      2 + (2 ^ m - 1) * ratShellBadSum m J := by
    unfold natExceptionalCount
    refine Nat.le_trans ?_ (rat_prefix_count_le m J)
    exact Nat.le_trans (countLt_mono_pred (N + 1) (fun _ _ hn => rc_dec_true (rc_of_dec_true hn).2))
      (countLt_mono_bound _ hNJ)
  have hsum := ratShellBadSum_bound hm hab hgeo J
  generalize a ^ m * 2 ^ n = Y at *
  generalize (a + b) ^ m = X at *
  have hYX : Y ^ J ≤ X ^ J := Nat.pow_le_pow_left (by omega) J
  calc natExceptionalCount HasFiniteStoppingTime N * a * Y ^ J
      ≤ (2 + (2 ^ m - 1) * ratShellBadSum m J) * a * Y ^ J :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hcnt)
    _ = 2 * a * Y ^ J + (2 ^ m - 1) * (ratShellBadSum m J * a * Y ^ J) := by
        rw [Nat.add_mul, Nat.add_mul]; ac_rfl
    _ ≤ 2 * a * X ^ J + (2 ^ m - 1) * ((a + b) * X ^ J) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ hYX) (Nat.mul_le_mul_left _ hsum)
    _ = (2 * a + (2 ^ m - 1) * (a + b)) * X ^ J := by
        rw [Nat.add_mul (2 * a), Nat.mul_assoc 2 a, Nat.mul_assoc (2 ^ m - 1) (a + b)]

private theorem rc_pow_lt_of_ge {x y D M₀ M : Nat} (hy : 0 < y) (hxy : x ≤ y)
    (hbase : x ^ M₀ * D < y ^ M₀) (hM : M₀ ≤ M) : x ^ M * D < y ^ M := by
  by_cases hx : x = 0
  · subst hx
    cases M₀ with
    | zero =>
      simp at hbase
      cases M with | zero => simpa using hbase | succ k => simp [hbase, Nat.pow_pos hy]
    | succ k =>
      have hM1 : 0 < M := by omega
      rw [Nat.zero_pow hM1, Nat.zero_mul]; exact Nat.pow_pos hy
  · have hdiff : M = M₀ + (M - M₀) := (Nat.add_sub_of_le hM).symm
    rw [hdiff, Nat.pow_add, Nat.pow_add, Nat.mul_right_comm (x ^ M₀) (x ^ (M - M₀)) D]
    exact Nat.lt_of_lt_of_le
      (Nat.mul_lt_mul_of_pos_right hbase (Nat.pow_pos (Nat.pos_of_ne_zero hx)))
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hxy _))

/-- Arithmetic core of the lift: from `c a Y^J ≤ C X^J`, `2^(m J) ≤ 2^(m+1) N` and the
domination `(X^q)^J * C^q 2^((m+1) p) < (2^(p m) Y^q)^J`, conclude `c^q < N^p`. -/
theorem rat_lift_arith {c a X Y C N m p q J : Nat} (ha : 0 < a)
    (hc : c * a * Y ^ J ≤ C * X ^ J) (h2 : 2 ^ (m * J) ≤ 2 ^ (m + 1) * N)
    (hdom : (X ^ q) ^ J * (C ^ q * 2 ^ ((m + 1) * p)) < (2 ^ (p * m) * Y ^ q) ^ J) :
    c ^ q < N ^ p := by
  have h1 : c ^ q * a ^ q * (Y ^ q) ^ J ≤ C ^ q * (X ^ q) ^ J := by
    have h := Nat.pow_le_pow_left hc q
    rwa [Nat.mul_pow, Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul,
      Nat.mul_comm J q, Nat.pow_mul, Nat.pow_mul] at h
  have h3 : (2 ^ (p * m) * Y ^ q) ^ J ≤ 2 ^ ((m + 1) * p) * N ^ p * (Y ^ q) ^ J := by
    have h4 : (2 ^ (p * m)) ^ J ≤ 2 ^ ((m + 1) * p) * N ^ p := by
      have h5 := Nat.pow_le_pow_left h2 p
      rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm (m * J) p,
        ← Nat.mul_assoc] at h5
      rw [← Nat.pow_mul]; exact h5
    rw [Nat.mul_pow]; exact Nat.mul_le_mul_right _ h4
  have h6 : C ^ q * (X ^ q) ^ J * 2 ^ ((m + 1) * p) <
      2 ^ ((m + 1) * p) * (N ^ p * (Y ^ q) ^ J) := by
    calc C ^ q * (X ^ q) ^ J * 2 ^ ((m + 1) * p)
        = (X ^ q) ^ J * (C ^ q * 2 ^ ((m + 1) * p)) := by ac_rfl
      _ < (2 ^ (p * m) * Y ^ q) ^ J := hdom
      _ ≤ 2 ^ ((m + 1) * p) * N ^ p * (Y ^ q) ^ J := h3
      _ = 2 ^ ((m + 1) * p) * (N ^ p * (Y ^ q) ^ J) := Nat.mul_assoc _ _ _
  rw [Nat.mul_comm _ (2 ^ ((m + 1) * p))] at h6
  have h7 := Nat.lt_of_mul_lt_mul_left h6
  have h8 : c ^ q * (Y ^ q) ^ J ≤ c ^ q * a ^ q * (Y ^ q) ^ J :=
    Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (Nat.pow_pos ha))
  exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt (Nat.le_trans h8 h1) h7)

/-- **General power-saving lift at `s = n/m`:** if `0 < a`, `0 < m`, `3^n a^m ≤ b^m`,
`2 a^m 2^n ≤ (a + b)^m` and `(a + b)^(m q) < 2^(p m + n q) a^(m q)`, then
`HasPowerSavingDensityOne HasFiniteStoppingTime p q`. The last condition says
`log2 (1 + b/a) - n/m < p/q`. -/
theorem rat_powerSaving_general {a b m n p q : Nat} (ha : 0 < a) (hm : 0 < m)
    (hab : 3 ^ n * a ^ m ≤ b ^ m) (hgeo : 2 * (a ^ m * 2 ^ n) ≤ (a + b) ^ m)
    (hratio : (a + b) ^ (m * q) < 2 ^ (p * m + n * q) * a ^ (m * q)) :
    HasPowerSavingDensityOne HasFiniteStoppingTime p q := by
  have hbase : ((a + b) ^ m) ^ q < 2 ^ (p * m) * (a ^ m * 2 ^ n) ^ q := by
    rw [← Nat.pow_mul, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul]
    calc (a + b) ^ (m * q) < 2 ^ (p * m + n * q) * a ^ (m * q) := hratio
      _ = 2 ^ (p * m) * (a ^ (m * q) * 2 ^ (n * q)) := by rw [Nat.pow_add]; ac_rfl
  let C := 2 * a + (2 ^ m - 1) * (a + b)
  have hXpos : 0 < ((a + b) ^ m) ^ q := Nat.pow_pos (Nat.pow_pos (by omega))
  have hDpos : 0 < C ^ q * 2 ^ ((m + 1) * p) :=
    Nat.mul_pos (Nat.pow_pos (by dsimp [C]; omega)) (Nat.two_pow_pos _)
  rcases pow_mul_lt_pow_of_lt hXpos hbase hDpos with ⟨J₁, _, hdom⟩
  refine ⟨2 ^ (m * J₁), fun N hN => ?_⟩
  have hN1 : 1 ≤ N := Nat.le_trans (Nat.one_le_two_pow) hN
  have hlt : N < 2 ^ bitLen N := lt_two_pow_bitLen N
  have hlow : 2 ^ (bitLen N - 1) ≤ N := two_pow_pred_bitLen_le hN1
  let J := bitLen N / m + 1
  have hmJ : m * J = m * (bitLen N / m) + m := Nat.mul_succ _ _
  have hdiv := Nat.div_add_mod (bitLen N) m
  have hmod := Nat.mod_lt (bitLen N) hm
  have hL1 : 1 ≤ bitLen N := by
    by_cases h : bitLen N = 0
    · rw [h] at hlt; omega
    · omega
  have hJ₁ : J₁ ≤ J := by
    have h : m * J₁ < bitLen N :=
      Nat.lt_of_not_ge (fun h => absurd (Nat.pow_le_pow_right (by decide : 0 < 2) h) (by omega))
    have : J₁ ≤ bitLen N / m := (Nat.le_div_iff_mul_le hm).mpr (by rw [Nat.mul_comm]; omega)
    omega
  have hNJ : N + 1 ≤ 2 ^ (m * J + 1) :=
    Nat.le_trans hlt (Nat.pow_le_pow_right (by decide) (by omega))
  have h2 : 2 ^ (m * J) ≤ 2 ^ (m + 1) * N := by
    calc 2 ^ (m * J) ≤ 2 ^ ((bitLen N - 1) + (m + 1)) :=
          Nat.pow_le_pow_right (by decide) (by omega)
      _ = 2 ^ (m + 1) * 2 ^ (bitLen N - 1) := by rw [Nat.pow_add, Nat.mul_comm]
      _ ≤ 2 ^ (m + 1) * N := Nat.mul_le_mul_left _ hlow
  have hdomJ := rc_pow_lt_of_ge (Nat.lt_of_le_of_lt (Nat.zero_le _) hbase)
    (Nat.le_of_lt hbase) hdom hJ₁
  exact rat_lift_arith ha (rat_exceptional_count_le hm hab hgeo hNJ) h2 hdomJ

/-! ### 4. The exponent `1082/1139` -/

/-- The exponent inequality for `s = 21/43`, `(a, b) = (914, 1563)`, `p/q = 1082/1139`:
`2477^48977 < 2^70445 * 914^48977`, checked through `fastPow`. -/
theorem rat_ratio_914_1563 :
    (914 + 1563) ^ (43 * 1139) < 2 ^ (1082 * 43 + 21 * 1139) * 914 ^ (43 * 1139) := by
  have h : fastPow 2477 48977 < fastPow 2 70445 * fastPow 914 48977 := by decide
  rw [fastPow_eq 2477 48977 (by decide), fastPow_eq 2 70445 (by decide),
    fastPow_eq 914 48977 (by decide)] at h
  rw [show 914 + 1563 = 2477 by decide, show 43 * 1139 = 48977 by decide,
    show 1082 * 43 + 21 * 1139 = 70445 by decide]
  exact h

/-- **Power-saving exponent `1082/1139 ≈ 0.9499561`:** eventually the number of `n ≤ N`
without finite stopping time satisfies `count^1139 < N^1082`. This is within `6e-7` of the
single-horizon limit `H_2(log_3 2) ≈ 0.9499555`. -/
theorem rat_power_saving_density_1082_1139 :
    HasPowerSavingDensityOne HasFiniteStoppingTime 1082 1139 :=
  rat_powerSaving_general (a := 914) (b := 1563) (m := 43) (n := 21) (by decide) (by decide)
    (by decide) (by decide) rat_ratio_914_1563

end SolveCollatz

end
