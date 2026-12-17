module

public import CFSG.Blueprint.NativeSporadic
public import CFSG.Foundations.Basic
public import CFSG.LocalAnalysis.ComponentClassification.FixedCommutingProduct
import CFSG.LocalAnalysis.ComponentClassification.RestrictedSporBasic
import CFSG.Mathlib.GroupTheory.Subgroup.Simple
import CFSG.Sporadic.ThSchreier.NodeInnerInvolution
import CFSG.Sporadic.ThSchreier.ThSchreierCase

namespace CFSG.SeitzReduction.LinearPilot
open CFSG
open Subgroup
open CFSG.Blueprint
open CFSG.ComponentClassification.FixedCommutingProduct (fixedSubgroup)
set_option linter.unusedSectionVars false

public theorem false_of_th_component {S : Type} [Group S] [Finite S] (hS : IsSimpleGroup S)
    (hna : ∃ a b : S, a * b ≠ b * a) (e : S ≃* NativeSporadic.Carrier .Th) {σ : MulAut S}
    (hσ : orderOf σ = 2) {D : Subgroup (fixedSubgroup σ)} (hD : IsComponent D) : False := by
  have := hS
  have hinn : σ ∈ ComponentClassification.OuterAutomorphisms.inner S := by
    rw [(Sporadic.ThSchreier.ctuc_Th_full_automorphism_group.2 S ⟨e⟩).1]
    exact Subgroup.mem_top σ
  obtain ⟨u, rfl⟩ := hinn
  have hu : orderOf u = 2 := by
    rw [← orderOf_injective _ (conj_injective_of_simple hna) u]
    exact hσ
  let φ := MulEquiv.subgroupCongr (ComponentClassification.AschbacherComponentInvolution.fixed_conjugation_eq_centralizer u)
  have hB := Quasithin.E6.Spor.isComponent_map_mulEquiv' φ hD
  have hchar :=
    ((Sporadic.ThSchreier.ctuc_Th_inner_involution_centralizers_characteristic_two).2.2 S
      ⟨e⟩).1 u hu
  exact ComponentClassification.RestrictedStd.Spor.compsSatisfy_of_charP hchar.1
    (fun (_ : Type) [Group _] => False) _ hB

end CFSG.SeitzReduction.LinearPilot
