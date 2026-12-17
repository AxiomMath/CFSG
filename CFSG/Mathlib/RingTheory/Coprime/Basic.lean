module

public import Mathlib.Tactic.NormNum.IsCoprime
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Int.Gcd
public import Init.Data.Nat.Coprime
public import Init.Data.Nat.Gcd
public import Mathlib.Algebra.GCDMonoid.Nat

/-!
# Supplementary lemmas for `Mathlib.RingTheory.Coprime.Basic`

Lemmas about notions from `Mathlib.RingTheory.Coprime.Basic` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem isCoprime_two_pow_of_odd {c : ℤ} (hc : Odd c) (e : ℕ) : IsCoprime ((2 : ℤ) ^ e) c := by
  obtain ⟨c', rfl⟩ := hc
  exact IsCoprime.pow_left ⟨-c', 1, by ring⟩

theorem isCoprime_two_pow_three (e : ℕ) : IsCoprime ((2 : ℤ) ^ e) 3 :=
  (by norm_num : IsCoprime (2 : ℤ) 3).pow_left

theorem odd_coprime_two_pow {g : ℕ} (hg : Odd g) (b : ℕ) : IsCoprime (g : ℤ) ((2 : ℤ) ^ b) := by
  refine IsCoprime.pow_right ?_
  obtain ⟨k, rfl⟩ := hg
  exact ⟨1, -(k : ℤ), by push_cast; ring⟩

theorem zpow_eq_one_of_coprime {G : Type*} [Group G] {x : G} {m : ℕ} {δ : ℤ} (hx : x ^ m = 1)
    (hδ : x ^ δ = 1) (hc : IsCoprime δ (m : ℤ)) : x = 1 := by
  obtain ⟨u, v, huv⟩ := hc
  have : x = x ^ (u * δ + v * (m : ℤ)) := by rw [huv, zpow_one]
  rw [this, zpow_add, mul_comm u δ, zpow_mul, hδ, one_zpow, one_mul, mul_comm v, zpow_mul,
    zpow_natCast, hx, one_zpow]

section

theorem theorem_6_8_int_isCoprime_of_natAbs_coprime
    {k : ℤ} {c : ℕ} (hkc : k.natAbs.Coprime c) :
    IsCoprime k (c : ℤ) := by
  rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_eq_natAbs]
  simpa using (Nat.Coprime.gcd_eq_one hkc)

theorem theorem_6_8_natAbs_coprime_of_int_isCoprime
    {k : ℤ} {a : ℕ} (hk : IsCoprime k (a : ℤ)) :
    k.natAbs.Coprime a := by
  rw [Nat.coprime_iff_gcd_eq_one]
  have hg : k.gcd (a : ℤ) = 1 := Int.isCoprime_iff_gcd_eq_one.mp hk
  rw [Int.gcd_eq_natAbs] at hg
  simpa using hg

end

end CFSG
