module

public import CFSG.ThirdParty.QiuzhenCFSG.GorensteinWalter.Classification
public import CFSG.ThirdParty.QiuzhenCFSG.GorensteinWalter.DihedralAut
public import CFSG.Permutation.FiveTransitive.CyclicTwoAutomorphismKernel
import CFSG.Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.IndexNormal

public noncomputable section

namespace CFSG.GorensteinWalter

universe u

theorem dihedral_subgroup_automorphism_isTwoGroup
    {G : Type u} [Group G] [Finite G]
    (S : Sylow 2 G) {m : ℕ} (hm : 1 ≤ m)
    (e : S ≃* DihedralGroup (2 ^ m))
    (U : Subgroup G) (hUS : U ≤ (S : Subgroup G))
    (hU : ¬ IsKleinFour U) : IsPGroup 2 (MulAut U) := by
  let U' : Subgroup (DihedralGroup (2 ^ m)) :=
    (U.subgroupOf (S : Subgroup G)).map e.toMonoidHom
  let eU : U ≃* U' :=
    (Subgroup.subgroupOfEquivOfLe hUS).symm.trans
      ((U.subgroupOf (S : Subgroup G)).equivMapOfInjective
        e.toMonoidHom e.injective)
  rcases isCyclic_or_dihedral_of_subgroup_dihedral_two_group hm U' with
    hcyclic | ⟨k, hk, ⟨f⟩⟩
  · let : IsCyclic U := eU.isCyclic.mpr hcyclic
    exact automorphism_two_group
      (IsPGroup.to_le S.isPGroup hUS)
  · have hk2 : 2 ≤ k := by
      by_contra h
      have hk1 : k = 1 := by omega
      subst k
      let f' : U ≃* DihedralGroup 2 := eU.trans f
      apply hU
      refine ⟨?_, ?_⟩
      · exact (Nat.card_congr f'.toEquiv).trans
          (IsKleinFour.card_four (G := DihedralGroup 2))
      · exact (Monoid.exponent_eq_of_mulEquiv f').trans
          (IsKleinFour.exponent_two (G := DihedralGroup 2))
    exact (dihedral_mulAut_is_twoGroup hk2).of_equiv
      (MulAut.congr (eU.trans f)).symm

end CFSG.GorensteinWalter

end

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo.Inputs1719

public theorem alt6_eq_top_of_index_le_five {H : Subgroup (alternatingGroup (Fin 6))}
    (hH : H.index ≤ 5) : H = ⊤ := by
  have : IsSimpleGroup (alternatingGroup (Fin 6)) := alternatingGroup.isSimpleGroup (by simp)
  have hcard : Nat.card (alternatingGroup (Fin 6)) = 360 := by
    rw [nat_card_alternatingGroup, Nat.card_fin]
    norm_num
  rcases (Subgroup.normalCore_normal H).eq_bot_or_eq_top with hb | ht
  · exfalso
    have hdvd := Subgroup.index_normalCore_dvd_factorial_index H
    rw [hb, Subgroup.index_bot, hcard] at hdvd
    have hle : H.index.factorial ≤ 120 := (Nat.factorial_le hH).trans (by norm_num)
    have := Nat.le_of_dvd (Nat.factorial_pos H.index) hdvd
    omega
  · exact le_antisymm le_top (ht ▸ Subgroup.normalCore_le H)

end CFSG.LocalAnalysis.UniquenessCase.PartTwo.Inputs1719
