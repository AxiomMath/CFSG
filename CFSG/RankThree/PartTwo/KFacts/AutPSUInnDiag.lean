module

public import CFSG.Milestones.ASVolI.A2OddAut

public section

namespace CFSG.RankThree.PartTwo.KFacts

open CFSG.ASVolI CFSG.ASVolI.ChA CFSG.LocalAnalysis.ComponentInitial
  CFSG.ClassicalGroups.UnitaryFlag

theorem map_range_psuConj_le_innDiagSubgroup {X : Type} [Group X] {n : ℕ} {K : Type}
    [Field K] (hu : UnitaryFieldData 2 n K) (e : X ≃* unitaryPSU hu 3) :
    (psuConj hu).range.map (MulAut.congr e.symm).toMonoidHom ≤ innDiagSubgroup X := by
  have : Finite K := hu.finite
  rintro _ ⟨A, ⟨a, rfl⟩, rfl⟩
  refine Subgroup.subset_closure (show IsInnDiagAut X _ from Or.inr (Or.inr ?_))
  refine ⟨n, K, inferInstance, inferInstance, e.trans
    (unitaryPSUEquiv hu (by norm_num : 1 ≤ 3)), (a : GL (Fin 3) K), ?_, ?_⟩
  · rw [hu.card, mul_comm 2 n, pow_mul]
  · have h1 := burnsideA26_isProjConjAut_u3 hu
      (e.trans (unitaryPSUEquiv hu (by norm_num : 1 ≤ 3))) a
    have h2 : MulAut.congr ((e.trans (unitaryPSUEquiv hu (by norm_num : 1 ≤ 3))).trans
        (unitaryPSUEquiv hu (by norm_num : 1 ≤ 3)).symm).symm (psuConj hu a) =
        MulAut.congr e.symm (psuConj hu a) := by
      ext x
      simp [MulAut.congr_apply]
    rwa [h2] at h1

end CFSG.RankThree.PartTwo.KFacts

end
