module

public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.Inputs1719.U34InvolutionGenModel
import CFSG.RankThree.PartTwo.Sec19.Item19Res6ProofUnitaryRank

namespace CFSG.LocalAnalysis.WeakClosure81.Asch6.U34
open CFSG.ClassicalGroups.UnitaryFlag
open CFSG.GH74.KGroups
open CFSG.RankThree.PartTwo.KFacts
open CFSG.LocalAnalysis.UniquenessCase.PartTwo.Inputs1719
open CFSG.LocalAnalysis.ComponentInitial

public theorem suField_not_mem_range :
    suField unitaryFieldData_GF16 unitaryFieldData_GF16.barEquiv ∉
      (MulAut.conj : unitarySU 2 2 GF16 3 →* MulAut (unitarySU 2 2 GF16 3)).range := by
  rintro ⟨s, hs⟩
  have hbar1 : unitaryFieldData_GF16.barEquiv ≠ 1 := by
    obtain ⟨c, hc⟩ := unitaryFieldData_GF16.exists_bar_ne
    intro h
    apply hc
    have h' := congrArg (fun σ : GF16 ≃+* GF16 => σ c) h
    simpa [UnitaryFieldData.barEquiv_apply] using h'
  have hdesc : psuField unitaryFieldData_GF16 unitaryFieldData_GF16.barEquiv =
      psuConj unitaryFieldData_GF16 ⟨s, unitarySU_le_unitaryIsom3 s.2⟩ := by
    ext x
    induction x using QuotientGroup.induction_on with
    | H y =>
      rw [psuField_mk, psuConj_mk]
      congr 1
      apply Subtype.ext
      rw [coe_suField, coe_suConj]
      have h1 : suField unitaryFieldData_GF16 unitaryFieldData_GF16.barEquiv y =
          s * y * s⁻¹ := by
        rw [← hs]
        rfl
      simpa [coe_suField] using
        congrArg (fun z : unitarySU 2 2 GF16 3 => (z : GL (Fin 3) GF16)) h1
  exact (CFSG.RankThree.PartTwo.Sec19.Item19Res6Proof.psuField_not_mem_psuConj_range
    (h := unitaryFieldData_GF16) hbar1) ⟨⟨s, unitarySU_le_unitaryIsom3 s.2⟩, hdesc.symm⟩

end CFSG.LocalAnalysis.WeakClosure81.Asch6.U34
