module

public import Mathlib.GroupTheory.Coxeter.Basic
public import Mathlib.SetTheory.Cardinal.Finite
import CFSG.LocalAnalysis.StandardType.GGCoxeterLabelCLLFaithful
import CFSG.Monster.B.Geometry.F4Weyl

namespace CFSG.StandardType.OrthF3

public theorem ct_oj_card_coxeterF4 :
    Nat.card (CoxeterMatrix.F₄).Group = 1152 := by
  have hC : GGIntCartan CoxeterMatrix.F₄ (CFSG.Blueprint.Chevalley.Tag.cartan .F4) := by
    refine ⟨by decide, fun i j hij => ?_⟩
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide
  have hM : CFSG.LieType.RootSystem.coxeterMatrix
      (CFSG.LieType.Chevalley.isFiniteType_cartan .F4) = CoxeterMatrix.F₄ :=
    coxeterMatrix_eq_of_ggIntCartan (CFSG.LieType.Chevalley.isFiniteType_cartan .F4) hC
  have h : Nat.card (CFSG.LieType.Chevalley.WeylGroup .F4) = 1152 :=
    CFSG.Monster.B.Geometry.card_f4WeylGroup
  change Nat.card ((CFSG.LieType.RootSystem.coxeterMatrix
    (CFSG.LieType.Chevalley.isFiniteType_cartan .F4)).Group) = 1152 at h
  rw [hM] at h
  exact h

end CFSG.StandardType.OrthF3
