/-
Copyright (c) 2026 The solve-collatz contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Collatz.Known.TerrasParity

/-!
# Monks (2006) for progressions with difference `2^e * 3^f` (`STRUCT-003`, part 1)

K. M. Monks, *The sufficiency of arithmetic progressions for the 3x+1 conjecture*,
Proc. Amer. Math. Soc. 134 (2006), 2861-2872, proves that the conjecture holds iff it holds on
any one arithmetic progression `a + d * n`. This file proves that equivalence in Lean core, with
no Mathlib, for every difference of the form `d = 2^e * 3^f`
(`collatzConjecture_iff_progression`). Differences with a prime factor `p ≥ 5` need Monks'
extra block argument, done in `MonksGeneral.lean`.

The key lemma is `exists_ancestor_in_class`: if `0 < m` and `3 ∤ m`, then every class
`a mod 2^e` and `a mod 3^f` contains arbitrarily large `y` whose orbit passes through `m`.

Proof outline.
* `2` is a primitive root modulo every `3^N` (`two_pow_hits`), from the lifting identity
  `2^(2 * 3^N) = 1 + 3^(N+1) * t` with `3 ∤ t` (`two_pow_lift`).
* Terras: shifting the start `x` by `2^(e+1) * q` shifts the `(e+1)`-th Terras iterate by
  `3^c * q`. Choosing `x ≡ a (mod 2^e)` whose last Terras step is odd makes the outputs an
  arithmetic progression `M0 + 3^c * q` with `M0 ≡ 2 (mod 3)` and `c ≥ 1`
  (`progression_outputs`).
* Pick `q ≡ q0 (mod 3^f)` so that the start is `≡ a (mod 3^f)`; then the output must lie in one
  unit class modulo `3^(c+f)`, and some `m * 2^k` lies there by the primitive-root lemma. Its
  orbit reaches `m` by `k` halvings.

The same argument appears, with Mathlib, in visvirial/collatz-conjecture-lean
(`Collatz/MonksArithProg.lean`, which also covers the general difference); this is an
independent core-Lean proof of the `2^e * 3^f` case, since that library cannot be imported.
-/

public section

namespace SolveCollatz

/-! ### 1. Powers of `2` modulo `3^N` -/

/-- **Lifting identity:** `2^(2 * 3^N) = 1 + 3^(N+1) * t` with `t` not divisible by `3`. -/
theorem two_pow_lift : ∀ N : Nat, ∃ t, 2 ^ (2 * 3 ^ N) = 1 + 3 ^ (N + 1) * t ∧ t % 3 ≠ 0
  | 0 => ⟨1, by decide, by decide⟩
  | N + 1 => by
    obtain ⟨t, ht, h3⟩ := two_pow_lift N
    refine ⟨t + 3 * (3 ^ N * t * t) + 3 * (3 ^ N * 3 ^ N * t * t * t), ?_, by omega⟩
    have hexp : 2 ^ (2 * 3 ^ (N + 1)) = (2 ^ (2 * 3 ^ N)) ^ 3 := by
      rw [← Nat.pow_mul, Nat.pow_succ, Nat.mul_assoc]
    rw [hexp, ht, Nat.pow_succ, Nat.pow_succ]
    grind

/-- `2^(2 * 3^N)` is `1` modulo `3^N`. -/
theorem two_pow_two_mul_three_pow_mod (N : Nat) : 2 ^ (2 * 3 ^ N) % 3 ^ N = 1 % 3 ^ N := by
  obtain ⟨t, ht, -⟩ := two_pow_lift N
  rw [ht, Nat.pow_succ, Nat.mul_assoc, Nat.add_mul_mod_self_left]

/-- `2 * 3^N` is a period of the powers of `2` modulo `3^N`. -/
theorem two_pow_period (N r j : Nat) : 2 ^ (r + 2 * 3 ^ N * j) % 3 ^ N = 2 ^ r % 3 ^ N := by
  rw [Nat.pow_add, Nat.pow_mul, Nat.mul_mod, Nat.pow_mod (2 ^ (2 * 3 ^ N)) j,
    two_pow_two_mul_three_pow_mod, ← Nat.pow_mod, Nat.one_pow, ← Nat.mul_mod, Nat.mul_one]

/-- A product of two numbers not divisible by `3` is not divisible by `3`. -/
theorem mul_mod_three_ne_zero {a b : Nat} (ha : a % 3 ≠ 0) (hb : b % 3 ≠ 0) :
    a * b % 3 ≠ 0 := by
  rw [Nat.mul_mod]
  rcases (by omega : a % 3 = 1 ∨ a % 3 = 2) with h | h <;>
    rcases (by omega : b % 3 = 1 ∨ b % 3 = 2) with h' | h' <;> simp [h, h']

/-- Residues modulo `3 * P` of `P * X + ρ` depend only on `X % 3`. -/
theorem mul_add_mod_three_mul {P X Y ρ : Nat} (h : X % 3 = Y % 3) :
    (P * X + ρ) % (3 * P) = (P * Y + ρ) % (3 * P) := by
  have hX : P * X + ρ = (P * (X % 3) + ρ) + 3 * P * (X / 3) := by
    have := Nat.div_add_mod X 3
    grind
  have hY : P * Y + ρ = (P * (Y % 3) + ρ) + 3 * P * (Y / 3) := by
    have := Nat.div_add_mod Y 3
    grind
  rw [hX, hY, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, h]

/-- Multiplying `3R * X + ρ` by `1 + 3R * t` adds `t * ρ` to the digit `X` modulo `3`. -/
theorem mul_one_add_digit (R t ρ X : Nat) :
    ∃ X', (3 * R * X + ρ) * (1 + 3 * R * t) = 3 * R * X' + ρ ∧
      X' % 3 = (X + t * ρ) % 3 :=
  ⟨X + t * ρ + 3 * (R * X * t), by grind, by omega⟩

/-- Lifting step for `two_pow_hits`: from modulus `3^(N+1)` to `3^(N+2)`. -/
theorem two_pow_hits_succ (N u i : Nat) (hu : u % 3 ≠ 0)
    (hi : 2 ^ i % 3 ^ (N + 1) = u % 3 ^ (N + 1)) :
    ∃ i', 2 ^ i' % 3 ^ (N + 2) = u % 3 ^ (N + 2) := by
  obtain ⟨t, hG, ht⟩ := two_pow_lift N
  have p1 : 2 ^ (i + 2 * 3 ^ N * 1) = 2 ^ i * 2 ^ (2 * 3 ^ N) := by
    rw [Nat.pow_add, Nat.mul_one]
  have p2 : 2 ^ (i + 2 * 3 ^ N * 2) = 2 ^ i * 2 ^ (2 * 3 ^ N) * 2 ^ (2 * 3 ^ N) := by
    rw [Nat.pow_add, Nat.pow_mul, Nat.pow_two, Nat.mul_assoc]
  generalize 2 ^ (2 * 3 ^ N) = G at p1 p2 hG
  have hP : 3 ^ (N + 1) = 3 * 3 ^ N := Nat.pow_succ'
  have hP2 : 3 ^ (N + 2) = 3 * (3 * 3 ^ N) := by rw [Nat.pow_succ', hP]
  rw [hP] at hi hG
  rw [hP2]
  generalize 3 ^ N = R at hi hG
  have hρ : u % (3 * R) % 3 ≠ 0 := by
    rw [Nat.mod_mod_of_dvd u (Nat.dvd_mul_right 3 R)]; exact hu
  have hs := mul_mod_three_ne_zero ht hρ
  have h0 : 2 ^ i = 3 * R * (2 ^ i / (3 * R)) + u % (3 * R) := by
    have := Nat.div_add_mod (2 ^ i) (3 * R); rw [hi] at this; exact this.symm
  have hu' : u = 3 * R * (u / (3 * R)) + u % (3 * R) := (Nat.div_add_mod u (3 * R)).symm
  generalize 2 ^ i / (3 * R) = α at h0
  generalize u % (3 * R) = ρ at h0 hu' hρ hs
  obtain ⟨X1, h1, hX1⟩ := mul_one_add_digit R t ρ α
  obtain ⟨X2, h2, hX2⟩ := mul_one_add_digit R t ρ X1
  rw [h0, hG, h1] at p1
  rw [h0, hG, h1, h2] at p2
  have hcases : α % 3 = (u / (3 * R)) % 3 ∨ X1 % 3 = (u / (3 * R)) % 3 ∨
      X2 % 3 = (u / (3 * R)) % 3 := by
    rcases (by omega : t * ρ % 3 = 1 ∨ t * ρ % 3 = 2) with h | h <;>
    rcases (by omega : α % 3 = 0 ∨ α % 3 = 1 ∨ α % 3 = 2) with h' | h' | h' <;> omega
  rcases hcases with h | h | h
  · exact ⟨i, by rw [h0, hu', mul_add_mod_three_mul h]⟩
  · exact ⟨_, by rw [p1, hu', mul_add_mod_three_mul h]⟩
  · exact ⟨_, by rw [p2, hu', mul_add_mod_three_mul h]⟩

/-- **`2` is a primitive root modulo `3^N`:** every residue not divisible by `3` is a power
of `2` modulo `3^N`. -/
theorem two_pow_hits : ∀ N u : Nat, u % 3 ≠ 0 → ∃ i, 2 ^ i % 3 ^ N = u % 3 ^ N
  | 0, u, _ => ⟨0, by rw [Nat.pow_zero, Nat.mod_one, Nat.mod_one]⟩
  | 1, u, hu => by
    rcases (by omega : u % 3 = 1 ∨ u % 3 = 2) with h | h
    · exact ⟨0, by rw [Nat.pow_one, h]⟩
    · exact ⟨1, by rw [Nat.pow_one, h]⟩
  | N + 2, u, hu => by
    obtain ⟨i, hi⟩ := two_pow_hits (N + 1) u hu
    exact two_pow_hits_succ N u i hu hi

/-- For `m, u` not divisible by `3`, some `m * 2^k` with `k ≥ B` is `≡ u (mod 3^N)`. -/
theorem mul_two_pow_hits (N m u B : Nat) (hm : m % 3 ≠ 0) (hu : u % 3 ≠ 0) :
    ∃ k, B ≤ k ∧ m * 2 ^ k % 3 ^ N = u % 3 ^ N := by
  obtain ⟨j, hj⟩ := two_pow_hits N m hm
  obtain ⟨i, hi⟩ := two_pow_hits N u hu
  have hpos : 0 < 3 ^ N := Nat.pow_pos (by decide)
  obtain ⟨c, hc⟩ : ∃ c, 2 * 3 ^ N = c + 1 := ⟨2 * 3 ^ N - 1, by omega⟩
  refine ⟨i + c * j + (c + 1) * B, by grind, ?_⟩
  have hsum : (i + c * j + (c + 1) * B) + j = i + 2 * 3 ^ N * (j + B) := by
    rw [hc]; grind
  rw [Nat.mul_mod, ← hj, ← Nat.mul_mod, Nat.mul_comm, ← Nat.pow_add, hsum, two_pow_period, hi]

/-- Every power of `2` has an inverse modulo `3^f` that is again a power of `2`. -/
theorem two_pow_inv (f n : Nat) : ∃ w, 2 ^ n * w % 3 ^ f = 1 % 3 ^ f := by
  have hpos : 0 < 3 ^ f := Nat.pow_pos (by decide)
  obtain ⟨c, hc⟩ : ∃ c, 2 * 3 ^ f = c + 1 := ⟨2 * 3 ^ f - 1, by omega⟩
  refine ⟨2 ^ (c * n), ?_⟩
  have hsum : n + c * n = 0 + 2 * 3 ^ f * n := by rw [hc]; grind
  rw [← Nat.pow_add, hsum, two_pow_period, Nat.pow_zero]

/-! ### 2. Terras: a residue class mod `2^(e+1)` maps onto a progression -/

/-- Some `x ≡ a (mod 2^e)` has an odd `e`-th Terras iterate. -/
theorem exists_class_odd_terrasIter (e a : Nat) :
    ∃ x, x % 2 ^ e = a % 2 ^ e ∧ terrasIter e x % 2 = 1 := by
  have h3 : 3 ^ countOnes (terrasParityVec e (a % 2 ^ e)) % 2 = 1 := by
    rw [Nat.pow_mod]; simp
  have hx (s : Nat) : (a % 2 ^ e + 2 ^ e * s) % 2 ^ e = a % 2 ^ e := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_mod]
  by_cases h : terrasIter e (a % 2 ^ e) % 2 = 1
  · exact ⟨a % 2 ^ e, Nat.mod_mod _ _, h⟩
  · refine ⟨a % 2 ^ e + 2 ^ e * 1, hx 1, ?_⟩
    rw [(terrasParityVec_mod_two_pow e (a % 2 ^ e) 1).2]
    omega

/-- **Outputs of a residue class:** there are `x ≡ a (mod 2^e)`, `M0 ≡ 2 (mod 3)`, `c ≥ 1` and
`K` with `collatzIter K (x + 2^(e+1) * q) = M0 + 3^c * q` for every `q`. -/
theorem progression_outputs (e a : Nat) :
    ∃ x M0 c K, x % 2 ^ e = a % 2 ^ e ∧ M0 % 3 = 2 ∧ 1 ≤ c ∧
      ∀ q, collatzIter K (x + 2 ^ (e + 1) * q) = M0 + 3 ^ c * q := by
  obtain ⟨x, hx, hodd⟩ := exists_class_odd_terrasIter e a
  refine ⟨x, terrasIter (e + 1) x, countOnes (terrasParityVec (e + 1) x),
    (e + 1) + countOnes (terrasParityVec (e + 1) x), hx, ?_, ?_, ?_⟩
  · rw [terrasIter_succ_right, terrasStep_odd hodd]
    omega
  · rw [terrasParityVec_add e 1 x, countOnes_append]
    simp [terrasParityVec, hodd, countOnes]
  · intro q
    have h := terrasParityVec_mod_two_pow (e + 1) x q
    have hb := collatzIter_eq_terrasIter (e + 1) (x + 2 ^ (e + 1) * q)
    rw [h.1, h.2] at hb
    exact hb

/-! ### 3. Ancestors in every class modulo `2^e` and `3^f` -/

/-- A start `≡ a (mod 3^f)` inside the progression `x + 2^(e+1) * q`. -/
theorem exists_shift_mod_three_pow (e f a x : Nat) :
    ∃ q0, (x + 2 ^ (e + 1) * q0) % 3 ^ f = a % 3 ^ f := by
  obtain ⟨w, hw⟩ := two_pow_inv f (e + 1)
  refine ⟨w * (a + (3 ^ f - x % 3 ^ f)), ?_⟩
  have hlt : x % 3 ^ f < 3 ^ f := Nat.mod_lt _ (Nat.pow_pos (by decide))
  have hdiv := Nat.div_add_mod x (3 ^ f)
  rw [Nat.add_mod, ← Nat.mul_assoc, Nat.mul_mod, hw, ← Nat.mul_mod, Nat.one_mul,
    ← Nat.add_mod]
  have hsum : x + (a + (3 ^ f - x % 3 ^ f)) = a + 3 ^ f * (x / 3 ^ f + 1) := by
    rw [Nat.mul_add, Nat.mul_one]; omega
  rw [hsum, Nat.add_mul_mod_self_left]

/-- If `z % P = u % P` and `u + P * a ≤ z`, then `z = u + P * δ` with `a ≤ δ`. -/
theorem eq_add_mul_of_mod_eq {z u P a : Nat} (hP : 0 < P) (hmod : z % P = u % P)
    (hle : u + P * a ≤ z) : ∃ δ, a ≤ δ ∧ z = u + P * δ := by
  have hd : P ∣ z - u := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq hmod)
  obtain ⟨δ, hδ⟩ := hd
  refine ⟨δ, Nat.le_of_mul_le_mul_left (by omega) hP, by omega⟩

/-- Assembly step of `exists_ancestor_in_class`, once the target `z = M0 + 3^c * q` is fixed. -/
theorem ancestor_of_output {e f a x M0 c K q0 z δ : Nat}
    (hout : ∀ q, collatzIter K (x + 2 ^ (e + 1) * q) = M0 + 3 ^ c * q)
    (hx : x % 2 ^ e = a % 2 ^ e) (hq0 : (x + 2 ^ (e + 1) * q0) % 3 ^ f = a % 3 ^ f)
    (hz : z = M0 + 3 ^ c * q0 + 3 ^ (c + f) * δ) (hδ : a ≤ δ) :
    ∃ y, a ≤ y ∧ y % 2 ^ e = a % 2 ^ e ∧ y % 3 ^ f = a % 3 ^ f ∧
      collatzIter K y = z := by
  refine ⟨x + 2 ^ (e + 1) * (q0 + 3 ^ f * δ), ?_, ?_, ?_, ?_⟩
  · have h1 : δ ≤ 3 ^ f * δ := Nat.le_mul_of_pos_left δ (Nat.pow_pos (by decide))
    have h2 : q0 + 3 ^ f * δ ≤ 2 ^ (e + 1) * (q0 + 3 ^ f * δ) :=
      Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
    omega
  · rw [Nat.pow_succ, Nat.mul_assoc, Nat.add_mul_mod_self_left, hx]
  · have : x + 2 ^ (e + 1) * (q0 + 3 ^ f * δ) =
        (x + 2 ^ (e + 1) * q0) + 3 ^ f * (2 ^ (e + 1) * δ) := by grind
    rw [this, Nat.add_mul_mod_self_left, hq0]
  · rw [hout, hz, Nat.pow_add]; grind

/-- **Ancestors in every class (key lemma):** if `0 < m` and `3 ∤ m`, then for all `a, e, f`
some `y ≥ a` with `y ≡ a (mod 2^e)` and `y ≡ a (mod 3^f)` reaches `m`. -/
theorem exists_ancestor_in_class (e f a m : Nat) (hm : 0 < m) (hm3 : m % 3 ≠ 0) :
    ∃ y K, a ≤ y ∧ y % 2 ^ e = a % 2 ^ e ∧ y % 3 ^ f = a % 3 ^ f ∧
      collatzIter K y = m := by
  obtain ⟨x, M0, c, K, hx, hM0, hc, hout⟩ := progression_outputs e a
  obtain ⟨q0, hq0⟩ := exists_shift_mod_three_pow e f a x
  have hu : (M0 + 3 ^ c * q0) % 3 ≠ 0 := by
    obtain ⟨c1, rfl⟩ : ∃ c1, c = c1 + 1 := ⟨c - 1, by omega⟩
    rw [Nat.pow_succ', Nat.mul_assoc]; omega
  obtain ⟨k, hkB, hk⟩ := mul_two_pow_hits (c + f) m (M0 + 3 ^ c * q0)
    (M0 + 3 ^ c * q0 + 3 ^ (c + f) * a) hm3 hu
  have hbig : M0 + 3 ^ c * q0 + 3 ^ (c + f) * a ≤ m * 2 ^ k := by
    have := @Nat.lt_two_pow_self k
    have := Nat.le_mul_of_pos_left (2 ^ k) hm
    omega
  obtain ⟨δ, hδ, hz⟩ := eq_add_mul_of_mod_eq (Nat.pow_pos (by decide)) hk hbig
  obtain ⟨y, hya, hy2, hy3, hyK⟩ := ancestor_of_output hout hx hq0 hz hδ
  refine ⟨y, K + k, hya, hy2, hy3, ?_⟩
  rw [← collatzIter_add, hyK, collatzIter_mul_two_pow]

/-! ### 4. Monks' equivalence for differences `2^e * 3^f` -/

/-- `0` is a fixed point of `collatzIter`. -/
theorem collatzIter_zero_start (K : Nat) : collatzIter K 0 = 0 := by
  induction K with
  | zero => rfl
  | succ K ih => exact ih

/-- The trivial cycle: `collatzIter (3 * K) 1 = 1`. -/
theorem collatzIter_three_mul_one (K : Nat) : collatzIter (3 * K) 1 = 1 := by
  induction K with
  | zero => rfl
  | succ K ih => rw [Nat.mul_succ, ← collatzIter_add, ih]; rfl

/-- If `y` reaches `m` and `y` reaches `1`, then `m` reaches `1`. -/
theorem reachesOne_of_ancestor {y m K t : Nat} (hK : collatzIter K y = m)
    (ht : collatzIter t y = 1) : collatzIter (2 * K + t) m = 1 := by
  rw [← hK, collatzIter_add, show K + (2 * K + t) = t + 3 * K by omega, ← collatzIter_add, ht,
    collatzIter_three_mul_one]

/-- Every positive orbit visits a number not divisible by `3`. -/
theorem exists_iter_mod_three_ne_zero (x : Nat) (hx : 0 < x) :
    ∃ i, collatzIter i x % 3 ≠ 0 := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases h3 : x % 3 = 0
    · by_cases h2 : x % 2 = 0
      · obtain ⟨i, hi⟩ := ih (x / 2) (by omega) (by omega)
        have hs : collatzStep x = x / 2 := by simp [collatzStep, h2]
        exact ⟨i + 1, by show collatzIter i (collatzStep x) % 3 ≠ 0; rw [hs]; exact hi⟩
      · have hs : collatzStep x = 3 * x + 1 := by simp [collatzStep, h2]
        exact ⟨1, by show collatzIter 0 (collatzStep x) % 3 ≠ 0; rw [hs]; simp [collatzIter]⟩
    · exact ⟨0, h3⟩

/-- A number `y ≥ a` with `y ≡ a` modulo `2^e` and `3^f` lies on the progression
`a + 2^e * 3^f * n`. -/
theorem eq_progression_of_mod {a e f y : Nat} (hya : a ≤ y) (h2 : y % 2 ^ e = a % 2 ^ e)
    (h3 : y % 3 ^ f = a % 3 ^ f) : ∃ n, y = a + 2 ^ e * 3 ^ f * n := by
  have hcop : Nat.Coprime (2 ^ e) (3 ^ f) := Nat.Coprime.pow e f (by decide)
  obtain ⟨n, hn⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop
    (Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq h2))
    (Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq h3))
  exact ⟨n, by omega⟩

/-- **Monks (2006), difference `2^e * 3^f`:** if every positive member of the progression
`a + 2^e * 3^f * n` reaches `1`, then every positive integer does. -/
theorem collatzConjecture_of_progression (a e f : Nat)
    (h : ∀ n, 0 < a + 2 ^ e * 3 ^ f * n →
      ∃ k, collatzIter k (a + 2 ^ e * 3 ^ f * n) = 1) :
    CollatzConjecture := by
  intro x hx
  obtain ⟨i, hi⟩ := exists_iter_mod_three_ne_zero x hx
  obtain ⟨y, K, hya, hy2, hy3, hyK⟩ :=
    exists_ancestor_in_class e f a (collatzIter i x) (collatzIter_pos i hx) hi
  obtain ⟨n, rfl⟩ := eq_progression_of_mod hya hy2 hy3
  have hypos : 0 < a + 2 ^ e * 3 ^ f * n := by
    refine Nat.pos_of_ne_zero fun h0 => ?_
    rw [h0, collatzIter_zero_start] at hyK
    exact absurd hyK.symm (Nat.ne_of_gt (collatzIter_pos i hx))
  obtain ⟨t, ht⟩ := h n hypos
  exact ⟨i + (2 * K + t), by rw [← collatzIter_add, reachesOne_of_ancestor hyK ht]⟩

/-- **Monks (2006), difference `2^e * 3^f`:** the conjecture holds iff it holds on the positive
members of one progression `a + 2^e * 3^f * n`. -/
theorem collatzConjecture_iff_progression (a e f : Nat) :
    CollatzConjecture ↔ ∀ n, 0 < a + 2 ^ e * 3 ^ f * n →
      ∃ k, collatzIter k (a + 2 ^ e * 3 ^ f * n) = 1 :=
  ⟨fun hc _ hn => hc _ hn, collatzConjecture_of_progression a e f⟩

end SolveCollatz
