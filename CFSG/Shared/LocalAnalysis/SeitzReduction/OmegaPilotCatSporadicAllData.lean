module

public import CFSG.Blueprint.NativeSporadic
public import CFSG.Foundations.Basic
public import CFSG.LocalAnalysis.ComponentClassification.FixedCommutingProduct
import CFSG.LocalAnalysis.SeitzReduction.OmegaPilotCatSporadicAllData
import CFSG.RankThree.PartOne.SPOR.Outer
import CFSG.Sporadic.Co2Schreier.Components

namespace CFSG.SeitzReduction.SporadicRefine
open CFSG
open Subgroup
open CFSG.Blueprint
open CFSG.ComponentClassification.FixedCommutingProduct (fixedSubgroup)
set_option linter.unusedSectionVars false

public theorem false_of_co2_component {S : Type} [Group S] [Finite S] (hS : IsSimpleGroup S)
    (hna : ∃ a b : S, a * b ≠ b * a) (e : S ≃* NativeSporadic.Carrier .Co2) {σ : MulAut S}
    (hσ : orderOf σ = 2) {D : Subgroup (fixedSubgroup σ)} (hD : IsComponent D) : False := by
  obtain ⟨u, rfl⟩ :=
    ComponentClassification.BMCase.inner_of_equiv e RankThree.PartOne.SPOR.allInner_Co2 σ
  obtain ⟨B, hB, -⟩ := OmegaPilot.exists_component_centralizer_of_conj u hD
  exact Sporadic.Co2Schreier.CTI_Co2_involution_centralizers_have_no_components e u
    (orderOf_eq_two_of_conj_of_simple hS hna hσ) B hB

end CFSG.SeitzReduction.SporadicRefine
