module

public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Int.DivMod.Basic
public import Init.Data.Int.DivMod.Bootstrap
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.List.Basic
public import Init.Data.Nat.Basic
public import Init.Data.Nat.Div.Basic
public import Init.Data.Nat.Dvd
public import Init.Data.Nat.Lemmas
public import Init.Data.Zero
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.SimpLemmas

/-!
# Supplementary lemmas for `Mathlib.Data.Nat.PadicValNat`

Lemmas about notions from `Mathlib.Data.Nat.PadicValNat` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

/-- `padicValNat p n = 0` if `p` does not divide `n`. -/
theorem padicValNat_eq_zero_of_not_dvd {p n : ℕ} (h : ¬ p ∣ n) : padicValNat p n = 0 := by
  rw [Nat.padicValNat_def, multiplicity_eq_zero_of_not_dvd h]

theorem padicValNat_four : padicValNat 2 4 = 2 := by
  rw [Nat.padicValNat_def, show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.multiplicity_prime_pow]

theorem padicValNat_lt_two {n : ℕ} (h0 : n ≠ 0) (h2 : n ≤ 2) : padicValNat 2 n < 2 := by
  interval_cases n
  · exact absurd rfl h0
  · rw [Nat.padicValNat_def]; norm_num
  · rw [Nat.padicValNat_def]; norm_num

theorem padicValNat_two_le {n k : ℕ} (hn : 0 < n) (h : n ≤ 2 ^ k) : padicValNat 2 n ≤ k :=
  (Nat.pow_le_pow_iff_right (by norm_num)).1
    ((Nat.le_of_dvd hn (by rw [Nat.padicValNat_def]; exact pow_multiplicity_dvd 2 n)).trans h)

theorem padicValNat_two_pow_mul_odd {a u : ℕ} (hu : Odd u) : padicValNat 2 (2 ^ a * u) = a := by
  have hu2 : ¬ 2 ∣ u := by
    obtain ⟨k, rfl⟩ := hu
    omega
  rw [Nat.padicValNat_def, multiplicity_base_pow_mul (p := 2) (n := u) (by norm_num) hu.pos.ne' a,
    multiplicity_eq_zero_of_not_dvd hu2, zero_add]

theorem padic_mul_m22f {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    padicValNat 2 (a * b) = padicValNat 2 a + padicValNat 2 b := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  simp only [Nat.padicValNat_def]
  exact Nat.multiplicity_mul (p := 2) ha hb

theorem v2_sq_sub {q : ℕ} (hq3 : 3 ≤ q) :
    padicValNat 2 (q ^ 2 - 1) = padicValNat 2 (q - 1) + padicValNat 2 (q + 1) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h : q ^ 2 - 1 = (q - 1) * (q + 1) := by
    have : 1 ≤ q := by omega
    zify [this, Nat.one_le_pow 2 q (by omega)]
    ring
  rw [h]
  simp only [Nat.padicValNat_def]
  rw [Nat.multiplicity_mul (p := 2) (by omega) (by omega)]

section

theorem padicValNat_factorial_two_pow (L : ℕ) :
    padicValNat 2 (2 ^ L).factorial = 2 ^ L - 1 := by
  rw [Nat.padicValNat_def]
  induction L with
  | zero => simp
  | succ L ih =>
    have h := multiplicity_factorial_mul (p := 2) (2 ^ L)
    have h1 : 1 ≤ 2 ^ L := Nat.one_le_two_pow
    rw [pow_succ', h, ih]
    omega

theorem padicValNat_sq_add {q : ℕ} (hq : q % 3 = 1) :
    padicValNat 3 (q ^ 2 + q + 1) = 1 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨t, rfl⟩ : ∃ t, q = 3 * t + 1 := ⟨q / 3, by omega⟩
  have hne : 3 * t ^ 2 + 3 * t + 1 ≠ 0 := by positivity
  have e : (3 * t + 1) ^ 2 + (3 * t + 1) + 1 = 3 * (3 * t ^ 2 + 3 * t + 1) := by ring
  simp only [Nat.padicValNat_def]
  rw [e, Nat.multiplicity_mul (by norm_num) hne, Nat.Prime.multiplicity_self]
  have h3 : multiplicity 3 (3 * t ^ 2 + 3 * t + 1) = 0 := by
    refine multiplicity_eq_zero_of_not_dvd ?_
    intro h
    have h1 : (3 : ℤ) ∣ 3 * (t : ℤ) ^ 2 + 3 * (t : ℤ) + 1 := by exact_mod_cast h
    omega
  rw [h3, add_zero]

theorem padicValNat_three_eq_zero_of_not_dvd {m : ℕ} (h : ¬ 3 ∣ m) : padicValNat 3 m = 0 := by
  simp only [Nat.padicValNat_def]
  exact multiplicity_eq_zero_of_not_dvd h

lemma padicValNat_three_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    padicValNat 3 (a * b) = padicValNat 3 a + padicValNat 3 b := by
  simp only [Nat.padicValNat_def]
  exact Nat.multiplicity_mul ha hb

theorem padicValNat_three_six : padicValNat 3 6 = 1 := by
  have h := Nat.multiplicity_mul (p := 3) (a := 3) (b := 2) (by norm_num) (by norm_num)
  rw [Nat.multiplicity_self (by norm_num),
    multiplicity_eq_zero_of_not_dvd (a := 3) (b := 2) (by norm_num)] at h
  rw [Nat.padicValNat_def, show (6 : ℕ) = 3 * 2 from rfl]
  simpa using h

lemma padicValNat_three_three : padicValNat 3 3 = 1 := by
  rw [Nat.padicValNat_def]
  exact Nat.multiplicity_self (by norm_num)

theorem padicValNat_two_le_of_dvd {a b : ℕ} (hb : b ≠ 0) (h : a ∣ b) :
    padicValNat 2 a ≤ padicValNat 2 b := by
  simpa only [Nat.padicValNat_def] using
    (multiplicity_dvd_iff_le hb).1 ((pow_multiplicity_dvd 2 a).trans h)

theorem padicValNat_two_pow (k : ℕ) : padicValNat 2 (2 ^ k) = k := by
  exact Nat.padicValNat_def.trans (Nat.multiplicity_prime_pow k)

theorem padicValNat_two_pow_cube_mul_odd {a x : ℕ} (hx : Odd x) :
    padicValNat 2 ((2 ^ a) ^ 3 * x) = 3 * a := by
  rw [← pow_mul, Nat.padicValNat_def, Nat.multiplicity_mul (by positivity) hx.pos.ne',
    Nat.multiplicity_prime_pow, multiplicity_eq_zero_of_not_dvd hx.not_two_dvd_nat, add_zero,
    mul_comm]

theorem padicValNat_two_twentyFour : padicValNat 2 24 = 3 := by
  have h : (24 : ℕ) = 2 ^ 3 * 3 := by norm_num
  rw [h]
  simp only [Nat.padicValNat_def]
  rw [Nat.multiplicity_mul (by norm_num) (by norm_num), Nat.multiplicity_prime_pow,
    multiplicity_eq_zero_of_not_dvd (by norm_num : ¬ (2 : ℕ) ∣ 3)]

theorem padicValNat_two_two_mul_odd {m : ℕ} (hm : Odd m) : padicValNat 2 (2 * m) = 1 := by
  simp only [Nat.padicValNat_def]
  have h2 : (2 : ℕ) ≠ 0 := by norm_num
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm
  rw [Nat.multiplicity_mul h2 hm0, Nat.multiplicity_self (by norm_num : 1 < 2)]
  have : ¬ 2 ∣ m := by
    rintro ⟨c, hc⟩
    obtain ⟨k, hk⟩ := hm
    omega
  rw [multiplicity_eq_zero_of_not_dvd this, add_zero]

theorem pow_dvd {p n : ℕ} : p ^ padicValNat p n ∣ n := by
  simp only [Nat.padicValNat_def]
  exact pow_multiplicity_dvd p n

theorem s16c167_padicValNat_two_le_two {n : ℕ} (hpos : 0 < n) (h4 : n ≤ 4) :
    padicValNat 2 n ≤ 2 := by
  by_contra h
  have h3 : 3 ≤ multiplicity 2 n := by
    rw [← Nat.padicValNat_def]
    exact not_le.1 h
  have hdvd : 2 ^ 3 ∣ n := (Nat.pow_dvd_iff_le_multiplicity (p := 2) (by norm_num) hpos.ne').mpr h3
  have h8 : 8 ≤ n := by simpa using Nat.le_of_dvd hpos hdvd
  omega

theorem v2_pow' (a k : ℕ) : padicValNat 2 (a ^ k) = k * padicValNat 2 a := by
  simp only [Nat.padicValNat_def]
  exact Nat.multiplicity_pow a k

lemma v3_one : padicValNat 3 1 = 0 := by simp [Nat.padicValNat_def]

section

variable {x : ℕ}

theorem padicValNat_pow_3a (hx : 3 ∣ x + 1) (k : ℕ) : padicValNat 3 (x ^ k) = 0 :=
  by
    rw [Nat.padicValNat_def]
    exact multiplicity_eq_zero_of_not_dvd fun h => by
      have := Nat.prime_three.dvd_of_dvd_pow h
      omega

end

end

end CFSG

end

namespace CFSG.HardMathSupport.Curtis.NaturalModuleCensus.ExcCross

public lemma padicValNat_three_four : padicValNat 3 4 = 0 :=
  padicValNat_eq_zero_of_not_dvd (by norm_num)

end CFSG.HardMathSupport.Curtis.NaturalModuleCensus.ExcCross
