module

public import CFSG.Adapters.ProjectiveSpecialLinear
public import CFSG.LocalAnalysis.ComponentClassification.Quasisimple
public import CFSG.LocalAnalysis.OddStandard.SmallF3.Omega.Sec6FactDefs

public section

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent
  instCommGroupOfIsSimpleGroupOfIsNilpotent

namespace CFSG.OddStandard.SmallF3.Omega

open Subgroup CFSG.Blueprint

variable {G : Type} [Group G]

theorem sec5_twoPrimeRes_eq_self [Finite G] {X : Subgroup G} (hX : IsQuasisimple X)
    (h2 : 2 ∣ Nat.card (X ⧸ center X)) : twoPrimeRes X = X := by
  have hOpen : CFSG.Open.IsQuasisimple ↥X := ⟨Group.isPerfect_def.mp hX.1, hX.2.1⟩
  refine le_antisymm (fg_twoPrimeRes_le X) ?_
  have : ((twoPrimeRes X).subgroupOf X).Normal := twoPrimeRes_subgroupOf_normal X
  rcases LieType.SeitzGeneration.ExcHigh.normal_central_or_top_of_isQuasisimple hOpen
    ((twoPrimeRes X).subgroupOf X) with hle | htop
  · exfalso
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨xbar, hxbar⟩ := exists_prime_orderOf_dvd_card'
      (G := ↥X ⧸ Subgroup.center ↥X) 2 h2
    let q : ↥X →* (↥X ⧸ Subgroup.center ↥X) := QuotientGroup.mk' (Subgroup.center ↥X)
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center ↥X) xbar
    change orderOf (q x) = 2 at hxbar
    have hqx_ne : q x ≠ 1 := by
      intro h
      rw [h, orderOf_one] at hxbar
      norm_num at hxbar
    have hqx_sq : (q x) ^ 2 = 1 := by rw [← hxbar, pow_orderOf_eq_one]
    have hxord_ne : orderOf x ≠ 0 := by
      have hfin : IsOfFinOrder x :=
        isOfFinOrder_iff_pow_eq_one.mpr ⟨Nat.card ↥X, Nat.card_pos, pow_card_eq_one'⟩
      exact hfin.orderOf_pos.ne'
    obtain ⟨a, b, hbodd, hxord⟩ := Nat.exists_eq_two_pow_mul_odd hxord_ne
    let y : ↥X := x ^ b
    have hqy : q y = q x := by
      show q (x ^ b) = q x
      rw [map_pow]
      obtain ⟨t, ht⟩ := hbodd
      rw [ht, pow_add, pow_mul, hqx_sq, one_pow, one_mul, pow_one]
    have hy_pow : y ^ (2 ^ a) = 1 := by
      show (x ^ b) ^ (2 ^ a) = 1
      rw [← pow_mul, mul_comm b (2 ^ a), ← hxord, pow_orderOf_eq_one]
    have hydvd : orderOf y ∣ 2 ^ a := orderOf_dvd_of_pow_eq_one hy_pow
    obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hydvd
    have hyY : (y : G) ∈ twoPrimeRes X :=
      Subgroup.subset_closure ⟨y.2, ⟨j, by rw [Subgroup.orderOf_coe, hj]⟩⟩
    have hy' : y ∈ (twoPrimeRes X).subgroupOf X := Subgroup.mem_subgroupOf.mpr hyY
    have hqy1 : q y = 1 := by
      rw [← MonoidHom.mem_ker, QuotientGroup.ker_mk']
      exact hle hy'
    rw [hqy] at hqy1
    exact hqx_ne hqy1
  · intro x hx
    have : (⟨x, hx⟩ : ↥X) ∈ (twoPrimeRes X).subgroupOf X := by
      rw [htop]
      exact Subgroup.mem_top _
    exact Subgroup.mem_subgroupOf.mp this

end CFSG.OddStandard.SmallF3.Omega
