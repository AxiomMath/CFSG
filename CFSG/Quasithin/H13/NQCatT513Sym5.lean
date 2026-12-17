module

public import CFSG.Quasithin.H13.NQCatT513Inner
import CFSG.Mathlib.GroupTheory.Nilpotent.LowerCentralSeries
import CFSG.Mathlib.GroupTheory.SpecificGroups.Alternating
import CFSG.Mathlib.GroupTheory.Nilpotent

public section

namespace CFSG.Quasithin.H13.NQCat.T513P

theorem alt5_le_of_sixty_dvd {R : Subgroup (Equiv.Perm (Fin 5))} (h60 : 60 ∣ Nat.card ↥R) :
    alternatingGroup (Fin 5) ≤ R := by
  set A := alternatingGroup (Fin 5) with hA
  have hAi : A.index = 2 := by
    have h := Subgroup.card_mul_index A
    rw [card_alternatingGroup_fin_five, Nat.card_perm, Nat.card_fin] at h
    have : (Nat.factorial 5) = 120 := rfl
    omega
  have hAn : A.Normal := Subgroup.normal_of_index_eq_two hAi
  set c := Nat.card ↥(R ⊓ A) with hc
  have hcR : Nat.card ↥(A.subgroupOf R) = c := by
    rw [← Subgroup.card_map_of_injective R.subtype_injective, Subgroup.subgroupOf_map_subtype,
      inf_comm]
  have hcA : Nat.card ↥(R.subgroupOf A) = c := by
    rw [← Subgroup.card_map_of_injective A.subtype_injective, Subgroup.subgroupOf_map_subtype]
  have h1 := Subgroup.card_mul_index (A.subgroupOf R)
  have h2 := Subgroup.card_mul_index (R.subgroupOf A)
  rw [hcR] at h1
  rw [hcA, card_alternatingGroup_fin_five] at h2
  have hrel : (A.subgroupOf R).index ∣ 2 := hAi ▸ Subgroup.relIndex_dvd_index_of_normal A R
  have hrel2 : (A.subgroupOf R).index ≤ 2 := Nat.le_of_dvd (by norm_num) hrel
  have hRpos : 60 ≤ Nat.card ↥R := Nat.le_of_dvd Nat.card_pos h60
  have hc30 : 30 ≤ c := by nlinarith
  have hidx : (R.subgroupOf A).index ≤ 2 := by nlinarith
  have hfact : ((R.subgroupOf A).index).factorial < Nat.card ↥A := by
    rw [card_alternatingGroup_fin_five]
    have : ((R.subgroupOf A).index).factorial ≤ Nat.factorial 2 := Nat.factorial_le hidx
    have h2' : Nat.factorial 2 = 2 := rfl
    omega
  have : IsSimpleGroup ↥A := by
    rw [hA]; exact alternatingGroup.isSimpleGroup (by simp)
  have hone := index_eq_one_of_simple (R.subgroupOf A) hfact
  exact Subgroup.relIndex_eq_one.mp hone

theorem false_of_sym5 {R : Subgroup (Equiv.Perm (Fin 5))} (h60 : 60 ∣ Nat.card ↥R)
    (U : Subgroup ↥R) (hidx : U.index ≤ 3) (hU : Group.IsSolvable ↥U) : False := by
  set A := alternatingGroup (Fin 5) with hA
  have : IsSimpleGroup ↥A := by
    rw [hA]; exact alternatingGroup.isSimpleGroup (by simp)
  have hAR := alt5_le_of_sixty_dvd h60
  set A' : Subgroup ↥R := A.subgroupOf R with hA'
  let e : ↥A' ≃* ↥A := Subgroup.subgroupOfEquivOfLe hAR
  have : IsSimpleGroup ↥A' := e.isSimpleGroup
  have hcA' : Nat.card ↥A' = 60 := by rw [Nat.card_congr e.toEquiv, card_alternatingGroup_fin_five]
  have hUi : U.index ≠ 0 := Subgroup.index_ne_zero_of_finite
  have hrel : (U.subgroupOf A').index ≤ 3 := by
    have h := Subgroup.relIndex_le_of_le_right (H := U) (le_top : A' ≤ ⊤)
      (by rw [Subgroup.relIndex_top_right]; exact hUi)
    rw [Subgroup.relIndex_top_right] at h
    exact h.trans hidx
  have hfact : ((U.subgroupOf A').index).factorial < Nat.card ↥A' := by
    rw [hcA']
    have : ((U.subgroupOf A').index).factorial ≤ Nat.factorial 3 := Nat.factorial_le hrel
    have h3 : Nat.factorial 3 = 6 := rfl
    omega
  have hAU : A' ≤ U := Subgroup.relIndex_eq_one.mp (index_eq_one_of_simple _ hfact)
  have hsA : Group.IsSolvable ↥A' :=
    Group.isSolvable_of_isSolvable_injective (Subgroup.inclusion_injective hAU)
  exact not_isSolvable_of_simple (S := ↥A') (by rw [hcA']; norm_num) hsA

end CFSG.Quasithin.H13.NQCat.T513P
