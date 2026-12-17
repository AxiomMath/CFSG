module

public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.NormNum.GCD
public import Init.Classical
public import Init.Core
public import Init.Data.Nat.Basic
public import Init.Data.Nat.Coprime
public import Init.Data.Nat.Div.Basic
public import Init.Data.Nat.Gcd
public import Init.Data.Nat.Lemmas
public import Init.Data.Zero

/-!
# Supplementary lemmas for `Mathlib.Algebra.Group.Int.Units`

Lemmas about notions from `Mathlib.Algebra.Group.Int.Units` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem conj_npow {G : Type} [Group G] {g x : G} {m : ℕ} (h : g * x * g⁻¹ = x ^ m) (n : ℕ) :
    g ^ n * x * (g ^ n)⁻¹ = x ^ (m ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc g ^ (n + 1) * x * (g ^ (n + 1))⁻¹ = g * (g ^ n * x * (g ^ n)⁻¹) * g⁻¹ := by group
      _ = g * x ^ (m ^ n) * g⁻¹ := by rw [ih]
      _ = (g * x * g⁻¹) ^ (m ^ n) := conj_pow.symm
      _ = x ^ (m ^ (n + 1)) := by rw [h, ← pow_mul, pow_succ, mul_comm]

theorem conj_pow_eq {M : Type*} [Group M] {Y u : M} {n : ℕ} (h : Y * u * Y⁻¹ = u ^ n) :
    ∀ j : ℕ, Y ^ j * u * (Y ^ j)⁻¹ = u ^ (n ^ j)
  | 0 => by rw [pow_zero, pow_zero, pow_one, one_mul, inv_one, mul_one]
  | j + 1 => by
    calc Y ^ (j + 1) * u * (Y ^ (j + 1))⁻¹ = Y * (Y ^ j * u * (Y ^ j)⁻¹) * Y⁻¹ := by
          rw [pow_succ']; group
      _ = (Y * u * Y⁻¹) ^ (n ^ j) := by rw [conj_pow_eq h j, conj_pow]
      _ = u ^ (n ^ (j + 1)) := by rw [h, ← pow_mul, pow_succ']

theorem conj_pow_iterate {Q : Type*} [Group Q] {a c : Q} {r : ℕ}
    (h : c * a * c⁻¹ = a ^ r) (j : ℕ) : c ^ j * a * (c ^ j)⁻¹ = a ^ (r ^ j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    calc c ^ (j + 1) * a * (c ^ (j + 1))⁻¹ = c * (c ^ j * a * (c ^ j)⁻¹) * c⁻¹ := by
          rw [pow_succ']; group
      _ = (c * a * c⁻¹) ^ (r ^ j) := by rw [ih, conj_pow]
      _ = a ^ (r ^ (j + 1)) := by rw [h, ← pow_mul, pow_succ']

theorem conj_pow_two_pow {G : Type*} [Group G] {a y : G} (h : y * a * y⁻¹ = a ^ 2) (k : ℕ) :
    y ^ k * a * (y ^ k)⁻¹ = a ^ (2 ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc y ^ (k + 1) * a * (y ^ (k + 1))⁻¹ = y * (y ^ k * a * (y ^ k)⁻¹) * y⁻¹ := by group
      _ = (y * a * y⁻¹) ^ (2 ^ k) := by rw [ih, conj_pow]
      _ = a ^ (2 ^ (k + 1)) := by rw [h, ← pow_mul, pow_succ, mul_comm]

theorem cube_two_pow_eq_one {G : Type} [Group G] {x : G} {k : ℕ} (h2 : x ^ (2 ^ k) = 1)
    (h3 : x ^ 3 = 1) : x = 1 := by
  have hcop : Nat.Coprime (2 ^ k) 3 := Nat.Coprime.pow_left k (by norm_num)
  have h := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one h2) (orderOf_dvd_of_pow_eq_one h3)
  rw [hcop.gcd_eq_one] at h
  exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp h)

theorem eq_one_of_pow_three_of_pow_two_pow {S : Type} [Group S] {e : S} (h3 : e ^ 3 = 1) {k : ℕ}
    (hk : e ^ 2 ^ k = 1) : e = 1 := by
  have hcop : Nat.Coprime (2 ^ k) 3 := Nat.Coprime.pow_left _ (by norm_num)
  exact orderOf_eq_one_iff.1 (Nat.eq_one_of_dvd_coprimes hcop (orderOf_dvd_of_pow_eq_one hk)
    (orderOf_dvd_of_pow_eq_one h3))

theorem pow_two_pow_add {G : Type*} [Group G] {a : G} {m : ℕ} (h : a ^ (2 ^ m) = 1) (n : ℕ) :
    a ^ (2 ^ (m + n)) = 1 := by
  rw [pow_add, pow_mul, h, one_pow]

theorem pow_two_pow_ne_one {Γ : Type*} [Group Γ] {γ : Γ} (h3 : γ ^ 3 = 1) (h1 : γ ≠ 1)
    (n : ℕ) : γ ^ 2 ^ n ≠ 1 := by
  intro h2
  apply h1
  have hd : orderOf γ ∣ Nat.gcd 3 (2 ^ n) :=
    Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one h3) (orderOf_dvd_of_pow_eq_one h2)
  have hcop : Nat.Coprime 3 (2 ^ n) := Nat.Coprime.pow_right _ (by norm_num)
  rw [hcop.gcd_eq_one, Nat.dvd_one] at hd
  exact orderOf_eq_one_iff.1 hd

section

open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem two_pow_of_commute {a b : G} (hab : Commute a b) {i j : ℕ} (ha : a ^ (2 ^ i) = 1)
    (hb : b ^ (2 ^ j) = 1) : (a * b) ^ (2 ^ (i + j)) = 1 := by
  rw [hab.mul_pow, pow_add, pow_mul, ha, one_pow, one_mul, mul_comm, pow_mul, hb, one_pow]

end

section

open scoped IsMulCommutative
variable {Γ : Type*} [Group Γ]

theorem eq_one_of_pow_two_pow_of_pow_three {x : Γ} {k : ℕ} (h2 : x ^ 2 ^ k = 1) (h3 : x ^ 3 = 1) : x = 1 := by
  have h := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one h2) (orderOf_dvd_of_pow_eq_one h3)
  rw [(Nat.Coprime.pow_left k (by norm_num : Nat.Coprime 2 3)).gcd_eq_one, Nat.dvd_one,
    orderOf_eq_one_iff] at h
  exact h

end

section

variable {G : Type*} [Group G]

theorem conj_pow_eq_zpow {r y : G} {t : ℤ} (hyr : y * r * y⁻¹ = r ^ t) (k : ℕ) :
    y ^ k * r * (y ^ k)⁻¹ = r ^ (t ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : y ^ (k + 1) * r * (y ^ (k + 1))⁻¹ = y * (y ^ k * r * (y ^ k)⁻¹) * y⁻¹ := by group
    rw [h1, ih, ← conj_zpow, hyr, ← zpow_mul, pow_succ']

theorem eq_pow_sq {g : G} {k : ℕ} (hg : g ^ 3 ^ k = 1) :
    g = (g ^ 2) ^ ((3 ^ k + 1) / 2) := by
  have hodd : Odd (3 ^ k) := Odd.pow (by decide)
  rw [← pow_mul, Nat.two_mul_div_two_of_even hodd.add_one, pow_succ, hg, one_mul]

theorem pow_conj {x z : G} {m : ℤ} (h : x * z * x⁻¹ = z ^ m) (n : ℕ) :
    x ^ n * z * (x ^ n)⁻¹ = z ^ (m ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc x ^ (n + 1) * z * (x ^ (n + 1))⁻¹ = x * (x ^ n * z * (x ^ n)⁻¹) * x⁻¹ := by group
      _ = x * z ^ (m ^ n) * x⁻¹ := by rw [ih]
      _ = (x * z * x⁻¹) ^ (m ^ n) := conj_zpow.symm
      _ = z ^ (m ^ (n + 1)) := by rw [h, ← zpow_mul, pow_succ']

end

section

variable {G : Type} [Group G]

theorem conj_eq_of_sq_conj_eq {y x : G} {k : ℕ} (hy : y ^ 3 ^ k = 1)
    (h2 : y ^ 2 * x * (y ^ 2)⁻¹ = x) : y * x * y⁻¹ = x := by
  obtain ⟨m, hm⟩ : Odd (3 ^ k) := Odd.pow ⟨1, rfl⟩
  have hyy : y = (y ^ 2) ^ (m + 1) := by
    rw [← pow_mul, show 2 * (m + 1) = 3 ^ k + 1 by omega, pow_succ y (3 ^ k), hy, one_mul]
  have hc : Commute (y ^ 2) x := mul_inv_eq_iff_eq_mul.mp h2
  rw [hyy, (hc.pow_left (m + 1)).eq, mul_inv_cancel_right]

end

section

theorem exists_pow_sq_eq_one {G : Type*} [Group G] {t : G} {m : ℕ} (htm : t ^ 2 ^ m = 1)
    (ht1 : t ≠ 1) : ∃ i : ℕ, (t ^ i) ^ 2 = 1 ∧ t ^ i ≠ 1 := by
  induction m with
  | zero =>
    rw [pow_zero, pow_one] at htm
    exact absurd htm ht1
  | succ m ih =>
    by_cases h : t ^ 2 ^ m = 1
    · exact ih h
    · refine ⟨2 ^ m, ?_, h⟩
      rw [← pow_mul, ← pow_succ]
      exact htm

lemma ggKGNt_inv_pow_pow_eq_one {G : Type*} [Group G] {p : ℕ} {x : G} {k : ℕ}
    (hx : x ^ p ^ k = 1) : x⁻¹ ^ p ^ k = 1 := by
  rw [inv_pow, hx, inv_one]

lemma ggKGNt_mul_pow_pow_eq_one {G : Type*} [Group G] {p : ℕ} {x y : G}
    (hcomm : Commute x y) {a b : ℕ} (hx : x ^ p ^ a = 1) (hy : y ^ p ^ b = 1) :
    (x * y) ^ p ^ (a + b) = 1 := by
  have hx' : x ^ p ^ (a + b) = 1 := by
    rw [show p ^ (a + b) = p ^ a * p ^ b from pow_add p a b, pow_mul, hx, one_pow]
  have hy' : y ^ p ^ (a + b) = 1 := by
    rw [show p ^ (a + b) = p ^ b * p ^ a by rw [pow_add, mul_comm], pow_mul, hy, one_pow]
  rw [hcomm.mul_pow (p ^ (a + b)), hx', hy', mul_one]

theorem pow_three_pow_two_eq_one_cv {G : Type} [Group G] {g : G} {n : ℕ} (h3 : g ^ 3 = 1)
    (h2 : g ^ 2 ^ n = 1) : g = 1 := by
  have hg : Nat.gcd 3 (2 ^ n) = 1 := Nat.Coprime.pow_right n (by norm_num)
  have h := pow_gcd_eq_one.2 ⟨h3, h2⟩
  rw [hg, pow_one] at h
  exact h

theorem s16t3_pow_three_of_pow_six {G : Type*} [Group G] (h6 : ∀ g : G, g ^ 6 = 1) :
    ∀ g : G, ∀ k : ℕ, g ^ 3 ^ k = 1 → g ^ 3 = 1 := by
  intro g k hk
  have hdk : orderOf g ∣ 3 ^ k := orderOf_dvd_of_pow_eq_one hk
  have hd6 : orderOf g ∣ 6 := orderOf_dvd_of_pow_eq_one (h6 g)
  have hcop : Nat.Coprime (orderOf g) 2 := by
    have h32 : Nat.Coprime (3 : ℕ) 2 := by decide
    exact (h32.pow_left k).coprime_dvd_left hdk
  have hd3 : orderOf g ∣ 3 := hcop.dvd_of_dvd_mul_left (by simpa using hd6)
  rwa [← orderOf_dvd_iff_pow_eq_one]

theorem sec5pu_pow_two_pow {M : Type*} [Group M] {x : M} {k m : ℕ} (hk : x ^ 2 ^ k = 1)
    (hm : k ≤ m) : x ^ 2 ^ m = 1 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [pow_add, pow_mul, hk, one_pow]

theorem sq_eq_one_of_pow_two_pow {G : Type*} [Group G]
    (h4 : ∀ w : G, w ^ 4 = 1 → w ^ 2 = 1) : ∀ (k : ℕ) (g : G), g ^ 2 ^ k = 1 → g ^ 2 = 1
  | 0, g, hg => by rw [pow_zero, pow_one] at hg; rw [hg, one_pow]
  | 1, g, hg => by rwa [pow_one] at hg
  | k + 2, g, hg => by
    have e4 : (g ^ 2 ^ k) ^ 4 = g ^ 2 ^ (k + 2) := by
      rw [← pow_mul]
      congr 1
      ring
    have e2 : (g ^ 2 ^ k) ^ 2 = g ^ 2 ^ (k + 1) := by rw [← pow_mul, ← pow_succ]
    exact sq_eq_one_of_pow_two_pow h4 (k + 1) g (by rw [← e2]; exact h4 _ (by rw [e4]; exact hg))

theorem two_elt_mul {G : Type*} [Group G] {a b : G} (hab : Commute a b) {m n : ℕ}
    (ha : a ^ (2 ^ m) = 1) (hb : b ^ (2 ^ n) = 1) : (a * b) ^ (2 ^ (m + n)) = 1 := by
  have h1 : a ^ (2 ^ (m + n)) = 1 := by
    rw [pow_add, pow_mul, ha, one_pow]
  have h2 : b ^ (2 ^ (m + n)) = 1 := by
    rw [pow_add, pow_mul', hb, one_pow]
  rw [hab.mul_pow, h1, h2, one_mul]

end

end CFSG
