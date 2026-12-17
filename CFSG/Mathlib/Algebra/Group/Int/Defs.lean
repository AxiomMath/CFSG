module

public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Computability.Reduce
public import Mathlib.Data.Nat.Prime.Int
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.LinearCombination
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Int.LemmasAux
public import Init.Data.Int.Order
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Tactic.Positivity.Basic

/-!
# Supplementary lemmas for `Mathlib.Algebra.Group.Int.Defs`

Lemmas about notions from `Mathlib.Algebra.Group.Int.Defs` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem arith_twisted_nonneg {q : ℕ} (hq : 1 ≤ q) (i : ℕ) :
    0 ≤ (q : ℤ) ^ i - (-1) ^ i := by
  have h1 : (1 : ℤ) ≤ (q : ℤ) ^ i := one_le_pow₀ (by exact_mod_cast hq)
  rcases neg_one_pow_eq_or ℤ i with h | h <;> rw [h] <;> linarith

theorem dvd_pow_sub_pow_mod (f k : ℕ) : ((3 : ℤ) ^ f - 1) ∣ (3 : ℤ) ^ k - 3 ^ (k % f) := by
  have h : (3 : ℤ) ^ k = ((3 : ℤ) ^ f) ^ (k / f) * 3 ^ (k % f) := by
    rw [← pow_mul, ← pow_add, Nat.div_add_mod]
  rw [h, ← sub_one_mul]
  apply dvd_mul_of_dvd_left
  simpa using sub_dvd_pow_sub_pow ((3 : ℤ) ^ f) 1 (k / f)

theorem key_cases (M a b : ℕ) (ν μ : ℤ) (hν : ν = 1 ∨ ν = -1 ∨ ν = 2 ∨ ν = -2)
    (hμ : μ = 1 ∨ μ = -1 ∨ μ = 2 ∨ μ = -2) (hcop : Int.gcd ν μ = 1)
    (key : (M : ℤ) ∣ (a : ℤ) * ν - 2 ^ b * μ)
    (hA1 : ¬ (M : ℤ) ∣ (a : ℤ) - 2 ^ b) (hA2 : ¬ (M : ℤ) ∣ (a : ℤ) + 2 ^ b)
    (hA3 : ¬ (M : ℤ) ∣ 2 * (a : ℤ) - 2 ^ b) (hA4 : ¬ (M : ℤ) ∣ 2 * (a : ℤ) + 2 ^ b)
    (hA5 : ¬ (M : ℤ) ∣ (a : ℤ) - 2 ^ (b + 1)) (hA6 : ¬ (M : ℤ) ∣ (a : ℤ) + 2 ^ (b + 1)) : False := by
  have n1 : ∀ u : ℤ, (M : ℤ) ∣ -u → (M : ℤ) ∣ u := fun u h => by simpa using h
  rcases hν with rfl | rfl | rfl | rfl <;> rcases hμ with rfl | rfl | rfl | rfl <;>
    try first
    | (exfalso; revert hcop; decide)
  · exact hA1 (by have : (a : ℤ) * 1 - 2 ^ b * 1 = a - 2 ^ b := by ring
                  rwa [this] at key)
  · exact hA2 (by have : (a : ℤ) * 1 - 2 ^ b * (-1) = a + 2 ^ b := by ring
                  rwa [this] at key)
  · exact hA5 (by have : (a : ℤ) * 1 - 2 ^ b * 2 = a - 2 ^ (b + 1) := by ring
                  rwa [this] at key)
  · exact hA6 (by have : (a : ℤ) * 1 - 2 ^ b * (-2) = a + 2 ^ (b + 1) := by ring
                  rwa [this] at key)
  · exact hA2 (n1 _ (by have : -((a : ℤ) + 2 ^ b) = (a : ℤ) * (-1) - 2 ^ b * 1 := by ring
                        rwa [this]))
  · exact hA1 (n1 _ (by have : -((a : ℤ) - 2 ^ b) = (a : ℤ) * (-1) - 2 ^ b * (-1) := by ring
                        rwa [this]))
  · exact hA6 (n1 _ (by have : -((a : ℤ) + 2 ^ (b + 1)) = (a : ℤ) * (-1) - 2 ^ b * 2 := by ring
                        rwa [this]))
  · exact hA5 (n1 _ (by have : -((a : ℤ) - 2 ^ (b + 1)) = (a : ℤ) * (-1) - 2 ^ b * (-2) := by ring
                        rwa [this]))
  · exact hA3 (by have : (a : ℤ) * 2 - 2 ^ b * 1 = 2 * a - 2 ^ b := by ring
                  rwa [this] at key)
  · exact hA4 (by have : (a : ℤ) * 2 - 2 ^ b * (-1) = 2 * a + 2 ^ b := by ring
                  rwa [this] at key)
  · exact hA4 (n1 _ (by have : -(2 * (a : ℤ) + 2 ^ b) = (a : ℤ) * (-2) - 2 ^ b * 1 := by ring
                        rwa [this]))
  · exact hA3 (n1 _ (by have : -(2 * (a : ℤ) - 2 ^ b) = (a : ℤ) * (-2) - 2 ^ b * (-1) := by ring
                        rwa [this]))

theorem seven_le {f : ℕ} (hf : 3 ≤ f) : (7 : ℤ) ≤ 2 ^ f - 1 := by
  have : (2 : ℤ) ^ 3 ≤ 2 ^ f := pow_le_pow_right₀ (by norm_num) hf
  norm_num at this; linarith

theorem sq_cases {n : ℕ} {k : ℤ} (h : (2 : ℤ) ^ (n + 2) ∣ k ^ 2 - 1) :
    (2 : ℤ) ^ (n + 1) ∣ k - 1 ∨ (2 : ℤ) ^ (n + 1) ∣ k + 1 := by
  obtain ⟨m, hm⟩ := h
  rcases Int.even_or_odd k with ⟨b, rfl⟩ | ⟨a, rfl⟩
  · exfalso
    have e1 : (b + b) ^ 2 - 1 = 2 * (2 * b * b - 1) + 1 := by ring
    have e2 : (2 : ℤ) ^ (n + 2) * m = 2 * (2 ^ (n + 1) * m) := by ring
    rw [e1, e2] at hm
    generalize 2 * b * b - 1 = B at hm
    generalize (2 : ℤ) ^ (n + 1) * m = M at hm
    omega
  · have hm' : a * (a + 1) = 2 ^ n * m := by
      have : (4 : ℤ) * (a * (a + 1)) = 4 * (2 ^ n * m) := by
        rw [show (4 : ℤ) * (a * (a + 1)) = (2 * a + 1) ^ 2 - 1 by ring, hm]
        ring
      exact mul_left_cancel₀ (by norm_num) this
    rcases Int.even_or_odd a with ⟨c, rfl⟩ | ⟨c, rfl⟩
    · left
      have hco : IsCoprime ((2 : ℤ) ^ n) (c + c + 1) :=
        IsCoprime.pow_left ⟨-c, 1, by ring⟩
      have hdvd : (2 : ℤ) ^ n ∣ (c + c) * (c + c + 1) := ⟨m, hm'⟩
      obtain ⟨d, hd⟩ := hco.dvd_of_dvd_mul_right hdvd
      exact ⟨d, by rw [pow_succ]; linear_combination 2 * hd⟩
    · right
      have hco : IsCoprime ((2 : ℤ) ^ n) (2 * c + 1) :=
        IsCoprime.pow_left ⟨-c, 1, by ring⟩
      have hdvd : (2 : ℤ) ^ n ∣ (2 * c + 1 + 1) * (2 * c + 1) := ⟨m, by rw [← hm']; ring⟩
      obtain ⟨d, hd⟩ := hco.dvd_of_dvd_mul_right hdvd
      exact ⟨d, by rw [pow_succ]; linear_combination 2 * hd⟩

theorem succ_dvd_toNat_pow_sub {q i : ℕ} (hq : 1 ≤ q) (hi : 1 ≤ i) :
    q + 1 ∣ (((q : ℤ) ^ i - (-1 : ℤ) ^ i).toNat) := by
  have hpos : (0 : ℤ) ≤ (q : ℤ) ^ i - (-1 : ℤ) ^ i := by
    have h1 : (1 : ℤ) ≤ (q : ℤ) ^ i := one_le_pow₀ (by exact_mod_cast hq)
    have h2 : (-1 : ℤ) ^ i ≤ 1 := by
      rcases neg_one_pow_eq_or ℤ i with h | h <;> rw [h]; norm_num
    by_cases hq1 : q = 1
    · subst hq1
      rcases neg_one_pow_eq_or ℤ i with h | h <;> rw [h] <;> norm_num
    · have h3 : (2 : ℤ) ≤ q := by omega
      have h4 : (2 : ℤ) ≤ (q : ℤ) ^ i := by
        calc (2 : ℤ) ≤ q := h3
          _ = (q : ℤ) ^ 1 := (pow_one _).symm
          _ ≤ (q : ℤ) ^ i := pow_le_pow_right₀ (by omega) hi
      linarith
  have hdvd : ((q + 1 : ℕ) : ℤ) ∣ (q : ℤ) ^ i - (-1 : ℤ) ^ i := by
    have := sub_dvd_pow_sub_pow (q : ℤ) (-1) i
    simpa [sub_neg_eq_add] using this
  have h2 : ((q + 1 : ℕ) : ℤ) ∣ (((q : ℤ) ^ i - (-1 : ℤ) ^ i).toNat : ℤ) := by
    rwa [Int.toNat_of_nonneg hpos]
  exact_mod_cast h2

theorem three_pow_dvd_three_mul_sub_one {b : ℕ} {m : ℤ} (h : (3 : ℤ) ^ b ∣ m ^ 3 - 1) :
    (3 : ℤ) ^ b ∣ 3 * (m - 1) := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp
  have h3 : (3 : ℤ) ∣ m - 1 := by
    have h1 : (3 : ℤ) ∣ m ^ 3 - 1 := (dvd_pow_self 3 hb.ne').trans h
    have h2 : (3 : ℤ) ∣ (m - 1) ^ 3 := by
      have e : (m - 1) ^ 3 = (m ^ 3 - 1) - 3 * (m * (m - 1)) := by ring
      rw [e]
      exact dvd_sub h1 (dvd_mul_right 3 _)
    exact Int.prime_three.dvd_of_dvd_pow h2
  obtain ⟨t, ht⟩ := h3
  have hco : IsCoprime ((3 : ℤ) ^ b) (1 + 3 * (t + t ^ 2)) :=
    IsCoprime.pow_left ⟨-(t + t ^ 2), 1, by ring⟩
  have e : m ^ 3 - 1 = 3 * (m - 1) * (1 + 3 * (t + t ^ 2)) := by
    have hm : m = 1 + 3 * t := by omega
    subst hm
    ring
  rw [e] at h
  exact hco.dvd_of_dvd_mul_right h

theorem three_pow_mul_le {e n : ℕ} (h : e < n) : (3 : ℤ) ^ e * 3 ≤ 3 ^ n := by
  rw [← pow_succ]
  exact pow_le_pow_right₀ (by norm_num) h

section

lemma ggKGEa_sq_ne_two (c : ℤ) : c ^ 2 ≠ 2 := by
  intro h
  have h' : c * c = 2 := by simpa [pow_two] using h
  have h3 : ((c : ZMod 3)) * (c : ZMod 3) = (2 : ZMod 3) := by
    rw [← Int.cast_mul, h']; norm_num
  have hno : ∀ x : ZMod 3, x * x ≠ (2 : ZMod 3) := by decide
  exact hno (c : ZMod 3) h3

theorem toNat_factor_le_plainOrd {q q' : ℕ} (h : q ≤ q') (i : ℕ) :
    ((q : ℤ) ^ i - (-1) ^ i).toNat ≤ ((q' : ℤ) ^ i - (-1) ^ i).toNat := by
  have : (q : ℤ) ^ i ≤ (q' : ℤ) ^ i := pow_le_pow_left₀ (by positivity) (by exact_mod_cast h) i
  exact Int.toNat_le_toNat (by linarith)

end

end CFSG
