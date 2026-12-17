module

public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Tactic.Group
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Int.DivMod.Basic
public import Init.Data.Int.DivMod.Bootstrap
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.List.Basic
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.Omega.Logic
public import Init.SimpLemmas

/-!
# Supplementary lemmas for `Mathlib.Algebra.CharZero.Quotient`

Lemmas about notions from `Mathlib.Algebra.CharZero.Quotient` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

section

open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem conj_eq_of_mem_zpowers {x r : G} (hx3 : x ^ 3 = 1) (hx1 : x ≠ 1) {m : ℕ}
    (hr : r ^ 3 ^ m = 1) (hmem : r * x * r⁻¹ ∈ Subgroup.zpowers x) : r * x * r⁻¹ = x := by
  have hord : orderOf x = 3 := orderOf_eq_prime hx3 hx1
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hmem
  have hk' : r * x * r⁻¹ = x ^ (k % 3) := by
    rw [← hk, ← zpow_mod_orderOf, hord]; norm_cast
  have hmod : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  rcases hmod with h0 | h1 | h2
  · exfalso
    rw [h0, zpow_zero] at hk'
    have : x = 1 := by
      have e : x = r⁻¹ * (r * x * r⁻¹) * r := by group
      rw [e, hk']; group
    exact hx1 this
  · rw [h1, zpow_one] at hk'; exact hk'
  · exfalso
    rw [h2] at hk'
    have h2' : x ^ ((2 : ℤ)) = x⁻¹ := by
      rw [eq_inv_iff_mul_eq_one, ← zpow_add_one, show (2 : ℤ) + 1 = (3 : ℕ) by norm_num,
        zpow_natCast, hx3]
    have hinv : r * x * r⁻¹ = x⁻¹ := hk'.trans h2'
    have hpow : ∀ j : ℕ, r ^ (2 * j + 1) * x * (r ^ (2 * j + 1))⁻¹ = x⁻¹ := by
      intro j
      induction j with
      | zero => simpa using hinv
      | succ j ih =>
        have e : r ^ (2 * (j + 1) + 1) = r * r * r ^ (2 * j + 1) := by
          rw [show 2 * (j + 1) + 1 = 2 + (2 * j + 1) by ring, pow_add, pow_two]
        calc r ^ (2 * (j + 1) + 1) * x * (r ^ (2 * (j + 1) + 1))⁻¹
            = r * (r * (r ^ (2 * j + 1) * x * (r ^ (2 * j + 1))⁻¹) * r⁻¹) * r⁻¹ := by
              rw [e]; group
          _ = r * (r * x⁻¹ * r⁻¹) * r⁻¹ := by rw [ih]
          _ = r * (r * x * r⁻¹)⁻¹ * r⁻¹ := by group
          _ = x⁻¹ := by rw [hinv, inv_inv, hinv]
    obtain ⟨j, hj⟩ : ∃ j, 3 ^ m = 2 * j + 1 := (Odd.pow (by decide : Odd 3)).exists_bit1
    have := hpow j
    rw [← hj, hr, one_mul, inv_one, mul_one] at this
    have hx2 : x ^ 2 = 1 := by
      rw [pow_two]
      calc x * x = x * x⁻¹ := by rw [← this]
        _ = 1 := mul_inv_cancel x
    have : x = 1 := by
      calc x = x ^ 3 * (x ^ 2)⁻¹ := by group
        _ = 1 := by rw [hx3, hx2]; group
    exact hx1 this

end

section

section

variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem res1_commute_of_threeElem_normalizer {c w : G} (hc3 : c ^ 3 = 1) {m : ℕ}
    (hw : w ^ 3 ^ m = 1) (hN : w ∈ Subgroup.normalizer (Subgroup.zpowers c : Set G)) :
    w * c = c * w := by
  have hwc : w * c * w⁻¹ ∈ Subgroup.zpowers c :=
    (Subgroup.mem_normalizer_iff.mp hN c).mp (Subgroup.mem_zpowers c)
  obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp hwc
  have hjmod : c ^ j = c ^ (j % 3) := by
    conv_lhs => rw [← Int.emod_add_mul_ediv j 3, zpow_add, zpow_mul]
    rw [show ((3 : ℤ)) = ((3 : ℕ) : ℤ) by norm_num, zpow_natCast, hc3, one_zpow, mul_one]
  rw [hjmod] at hj
  obtain h0 | h1 | h2 : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
  · rw [h0, zpow_zero] at hj
    have : c = 1 := by
      have e : c = w⁻¹ * (w * c * w⁻¹) * w := by group
      rw [e, ← hj]
      group
    rw [this, mul_one, one_mul]
  · rw [h1, zpow_one] at hj
    calc w * c = w * c * w⁻¹ * w := by group
      _ = c * w := by rw [← hj]
  · rw [h2] at hj
    have hinv : w * c * w⁻¹ = c⁻¹ := by
      rw [← hj]
      have : c ^ (2 : ℤ) = c⁻¹ * c ^ 3 := by group
      rw [this, hc3, mul_one]
    have hw2 : w ^ 2 * c = c * w ^ 2 := by
      have e : w ^ 2 * c * (w ^ 2)⁻¹ = w * (w * c * w⁻¹) * w⁻¹ := by
        rw [sq]
        group
      have e2 : w ^ 2 * c * (w ^ 2)⁻¹ = c := by
        rw [e, hinv]
        have : w * c⁻¹ * w⁻¹ = (w * c * w⁻¹)⁻¹ := by group
        rw [this, hinv, inv_inv]
      calc w ^ 2 * c = w ^ 2 * c * (w ^ 2)⁻¹ * w ^ 2 := by group
        _ = c * w ^ 2 := by rw [e2]
    obtain ⟨t, ht⟩ : ∃ t, 3 ^ m + 1 = 2 * t := by
      obtain ⟨u, hu⟩ : Odd (3 ^ m) := Odd.pow (by decide)
      exact ⟨u + 1, by omega⟩
    have hwt : w = (w ^ 2) ^ t := by
      rw [← pow_mul, ← ht, pow_succ, hw, one_mul]
    rw [hwt]
    exact (Commute.pow_left (show Commute (w ^ 2) c from hw2) t).eq

end

end

end CFSG
