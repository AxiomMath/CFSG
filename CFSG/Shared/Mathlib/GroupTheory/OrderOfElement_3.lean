module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.GCD

namespace CFSG
open scoped Pointwise
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem commute_of_sg {x y : G} (h : x * y * x⁻¹ = y) : Commute x y :=
  mul_inv_eq_iff_eq_mul.mp h

end CFSG

namespace CFSG.Quasithin.A4
variable {G : Type*} [Group G]

public theorem mem_zpowers_pow_of_coprime {x : G} {n : ℕ} (h : Nat.Coprime n (orderOf x)) :
    x ∈ Subgroup.zpowers (x ^ n) := by
  obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.mpr h
  refine ⟨a, ?_⟩
  have hxo : x ^ (orderOf x : ℤ) = 1 := by rw [zpow_natCast, pow_orderOf_eq_one]
  have h1 : x ^ (a * n + b * (orderOf x : ℤ)) = x := by rw [hab, zpow_one]
  have h2 : x ^ (a * n + b * (orderOf x : ℤ)) = x ^ (a * n) := by
    rw [zpow_add, mul_comm b, zpow_mul x _ b, hxo, one_zpow, mul_one]
  calc (x ^ n) ^ a = x ^ (a * n) := by rw [← zpow_natCast, ← zpow_mul, mul_comm]
    _ = x := h2.symm.trans h1

end CFSG.Quasithin.A4

namespace CFSG
variable {G : Type} [Group G] [Finite G] {z : G}

omit [Finite G] in
public theorem mul_self_eq_one_of_orderOf_eq_two (hz : orderOf z = 2) : z * z = 1 := by
  rw [← sq, ← hz, pow_orderOf_eq_one]

end CFSG

namespace CFSG.GH74.GLS.Stage1.Thm3.Sec8.Basic

public theorem pow_card_of_mem {G : Type*} [Group G] [Finite G] {H : Subgroup G} {x : G} (hx : x ∈ H) :
    x ^ Nat.card ↥H = 1 := by
  have h1 : (⟨x, hx⟩ : ↥H) ^ Nat.card ↥H = 1 := pow_card_eq_one'
  have h3 := congrArg Subtype.val h1
  rw [Subgroup.coe_pow] at h3
  exact h3

end CFSG.GH74.GLS.Stage1.Thm3.Sec8.Basic

namespace CFSG.AGLEmbeddingD2.GN
open scoped commutatorElement
variable {G : Type*} [Group G]

public theorem exists_pow_two_odd [Finite G] (h : G) : ∃ a : ℕ, Odd (orderOf (h ^ 2 ^ a)) := by
  set a := (orderOf h).factorization 2 with ha
  refine ⟨a, ?_⟩
  have hmodd : Odd (orderOf h / 2 ^ a) := by
    have : ¬ 2 ∣ orderOf h / 2 ^ a := Nat.not_dvd_ordCompl Nat.prime_two (orderOf_pos h).ne'
    exact Nat.odd_iff.mpr (by omega)
  have : orderOf (h ^ 2 ^ a) = orderOf h / 2 ^ a := by
    rw [orderOf_pow' _ (by positivity)]
    have hg : Nat.gcd (orderOf h) (2 ^ a) = 2 ^ a := Nat.gcd_eq_right (Nat.ordProj_dvd _ _)
    rw [hg]
  rw [this]; exact hmodd

end CFSG.AGLEmbeddingD2.GN

namespace CFSG
variable {K : Type*} [Field K]

public theorem units_pow_three_of_card_four (hK : Nat.card K = 4) (u : Kˣ) : u ^ 3 = 1 := by
  have h : Nat.card Kˣ = 3 := by rw [Nat.card_units, hK]
  rw [← h]
  exact pow_card_eq_one'

end CFSG

namespace CFSG
variable {K : Type} [Field K]

public theorem unit_pow_three (hK : Nat.card K = 4) (t : Kˣ) : t ^ 3 = 1 := by
  have h : Nat.card Kˣ = 3 := by rw [Nat.card_units, hK]
  rw [← h]
  exact pow_card_eq_one'

end CFSG
