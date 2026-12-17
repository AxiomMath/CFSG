module

public import CFSG.LocalAnalysis.EvenSporadicStandard.Co3Std.CentT.Basic
public import CFSG.LocalAnalysis.EvenSporadicStandard.Co3Std.CentT.Sp62

public section

namespace CFSG.EvenSporadicStandard.Co3Std.CentT

open Subgroup CFSG.Open CFSG.Blueprint
open CFSG.ComponentClassification.FixedCommutingProduct (fixedSubgroup)

private def fixedSubgroupCongrAut {K K' : Type} [Group K] [Group K'] (e : K ≃* K')
    (ζ : MulAut K) : fixedSubgroup ζ ≃* fixedSubgroup (MulAut.congr e ζ) where
  toFun x := ⟨e x, by
    rw [ComponentClassification.CatFC.nfdc_mem_fixedSubgroup, szT_congr_apply, MulEquiv.symm_apply_apply]
    exact congrArg e (ComponentClassification.CatFC.nfdc_mem_fixedSubgroup.mp x.2)⟩
  invFun y := ⟨e.symm y, by
    rw [ComponentClassification.CatFC.nfdc_mem_fixedSubgroup]
    apply e.injective
    rw [← szT_congr_apply, MulEquiv.apply_symm_apply]
    exact ComponentClassification.CatFC.nfdc_mem_fixedSubgroup.mp y.2⟩
  left_inv x := Subtype.ext (e.symm_apply_apply (x : K))
  right_inv y := Subtype.ext (e.apply_symm_apply (y : K'))
  map_mul' x y := Subtype.ext (map_mul e (x : K) (y : K))

theorem FixLarge.of_mulEquiv {K K' : Type} [Group K] [Group K'] (e : K ≃* K')
    (h : FixLarge K) : FixLarge K' := by
  intro ζ' hζ'
  let ζ : MulAut K := (MulAut.congr e).symm ζ'
  have hcongr : MulAut.congr e ζ = ζ' := MulEquiv.apply_symm_apply (MulAut.congr e) ζ'
  have hζ : ζ * ζ = 1 := by
    apply (MulAut.congr e).injective
    rw [map_mul, map_one, hcongr, hζ']
  have hcard : Nat.card (fixedSubgroup ζ') = Nat.card (fixedSubgroup ζ) := by
    rw [← hcongr]
    exact (Nat.card_congr (fixedSubgroupCongrAut e ζ).toEquiv).symm
  rw [hcard]
  exact h ζ hζ

section Sp62Certified


theorem fixLarge_of_isSp62Cover {K : Type} [Group K] [Finite K] (h : IsSp62Cover K) :
    FixLarge K := by
  intro ζ hζ
  exact h.four_lt_fixed ζ hζ

end Sp62Certified

end CFSG.EvenSporadicStandard.Co3Std.CentT
