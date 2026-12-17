module

public import Mathlib.GroupTheory.SpecificGroups.Alternating
import CFSG.Mathlib.GroupTheory.OrderOfElement

namespace CFSG.ComponentClassification.RankTwoSporadic.J2End
open Subgroup
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G] {A : Subgroup G}

omit [Finite G] in
public theorem eq_one_of_mem_of_sq_eq_one (hZ : Odd (Nat.card (center A))) {z : G} (hzA : z ∈ A)
    (hzK : z ∈ centralizer (A : Set G)) (h2 : z ^ 2 = 1) : z = 1 := by
  have hodd := odd_orderOf_of_mem_inf hZ hzA hzK
  rcases (Nat.dvd_prime Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one h2) with h | h
  · exact orderOf_eq_one_iff.mp h
  · rw [h] at hodd
    exact absurd hodd (by decide)

end CFSG.ComponentClassification.RankTwoSporadic.J2End

namespace CFSG.OddStandard.SmallF3.Omega

public theorem zpowers_sq_eq_one {H : Type} [Group H] {t : H} (ht : orderOf t = 2)
    {p : H} (hp : p ∈ Subgroup.zpowers t) : p ^ 2 = 1 := by
  rcases sft_zpowers_cases ht hp with h1 | h1
  · rw [h1]
    exact one_pow 2
  · rw [h1, ← ht]
    exact pow_orderOf_eq_one t

end CFSG.OddStandard.SmallF3.Omega

namespace CFSG.Semidihedral.FixedCoreNontrivial
variable {G : Type*} [Group G]

public theorem ne_inv_of_odd {x : G} (hx : Odd (orderOf x)) (hx1 : x ≠ 1) : x⁻¹ ≠ x := by
  intro hinv
  apply hx1
  apply eq_one_of_odd_of_mul_self hx
  calc x * x = x⁻¹ * x := by rw [hinv]
    _ = 1 := inv_mul_cancel x

end CFSG.Semidihedral.FixedCoreNontrivial

namespace CFSG.RankThree.PartTwo.Sec15.Sylow155R1

public theorem orderOf_ne_fifteen_a7 (x : alternatingGroup (Fin 7)) : orderOf x ≠ 15 := by
  rw [← Subgroup.orderOf_coe]
  exact orderOf_ne_fifteen x

end CFSG.RankThree.PartTwo.Sec15.Sylow155R1

namespace CFSG.GroupTheory.InvolutionHexagon
variable {G : Type*} [Group G]

public theorem orderOf_mul_eq_two {u v : G} (hu : orderOf u = 2) (hv : orderOf v = 2) (huv : u ≠ v)
    (hc : u * v = v * u) : orderOf (u * v) = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hu1 := mul_self_of_orderOf_eq_two hu
  have hv1 := mul_self_of_orderOf_eq_two hv
  refine orderOf_eq_prime ?_ fun h => huv ?_
  · rw [sq, mul_assoc, ← mul_assoc v, ← hc, mul_assoc, hv1, mul_one, hu1]
  · calc u = u * (v * v) := by rw [hv1, mul_one]
      _ = (u * v) * v := by rw [mul_assoc]
      _ = v := by rw [h, one_mul]

end CFSG.GroupTheory.InvolutionHexagon

namespace CFSG.EvenSporadicStandard.HSStd.InvCent

public theorem no_order_fifteen_alternatingGroup_six :
    ∀ a : alternatingGroup (Fin 6), orderOf a ≠ 15 := by
  intro a ha
  have hcoe : orderOf ((a : Equiv.Perm (Fin 6))) = 15 := by
    rw [Subgroup.orderOf_coe]; exact ha
  exact perm_fin_six_orderOf_ne_fifteen (a : Equiv.Perm (Fin 6)) hcoe

end CFSG.EvenSporadicStandard.HSStd.InvCent
