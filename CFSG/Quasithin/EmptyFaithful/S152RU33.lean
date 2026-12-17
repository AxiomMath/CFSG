module

public import CFSG.Quasithin.EmptyFaithful.S152RDef
public import CFSG.LinearAlgebra.LinearGroups.UnitaryThreeOverNineInvolutionsAction
public import CFSG.Adapters.ProjectiveSpecialLinear
public import CFSG.Assembly.GL83LieDefs
public import CFSG.ThirdParty.QiuzhenCFSG.BenderSuzuki.PFAppendixIII.Basic
import CFSG.Mathlib.GroupTheory.Abelianization.Finite
import CFSG.Shared.LinearAlgebra.LinearGroups.UnitaryThreeOverNineInvolutionsAction

public section

namespace CFSG.Quasithin

open CFSG.LinearGroups.UnitaryThreeOverNine CFSG.Assembly.LowTwoRank
open CFSG.ClassicalGroups.UnitaryFlag CFSG.LocalAnalysis.ComponentInitial

theorem noE9CentralizedByInvolution_of_isPSU_three_three {X : Type} [Group X]
    (h : StatedClassicalModel X .PSU 3 3 1) : NoE9CentralizedByInvolution X := by
  obtain ⟨-, F, _, _, hF, ⟨e⟩⟩ := h
  have hF9 : Nat.card F = 9 := by rw [hF]; norm_num
  have hbot := statedScalars_subgroupOf_statedSU_eq_bot hF9
  let e2 : StatedProj (StatedSU 3 3 F) ≃* StatedSU 3 3 F :=
    (QuotientGroup.quotientMulEquivOfEq hbot).trans QuotientGroup.quotientBot
  refine NoE9CentralizedByInvolution.of_mulEquiv (e.trans e2) ?_
  refine noE9CentralizedByInvolution_of_not_dvd fun l hl2 hl1 hdvd => ?_
  have hord : orderOf l = 2 := orderOf_eq_prime (by rw [pow_two]; exact hl2) hl1
  rw [H13.NQBlock.card_centralizer_of_orderOf_eq_two hF9 hord] at hdvd
  omega

end CFSG.Quasithin
