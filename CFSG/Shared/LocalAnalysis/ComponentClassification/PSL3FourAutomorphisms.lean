module

public import CFSG.LocalAnalysis.ComponentClassification.PSL3FourActionData
public import CFSG.Sporadic.SmallOddCore.Assembly
import CFSG.LocalAnalysis.ComponentClassification.PSL3FourAutomorphisms

namespace CFSG.GH74.GLS.IVK
open Subgroup
open CFSG
open CFSG.Sporadic.SmallOddCore
open CFSG.ComponentClassification.PSL3Four (TabRep Enumerates enumerates_R enumerates_C₂ enumerates_C₃ tabRep_r₂ tabRep_r₃ full_automorphism_action S_le_R conj_mem_S centralizer_S_inf_R r₁R r₂R r₃R r₄R orderOf_eq_two_iff eq_conj_of_isConj card_C₁ card_C₂ card_C₃ card_C₄ nonempty_equiv_of_stated r₁ r₂ r₃ r₄ C₁ C₂ C₃ C₄)
open scoped commutatorElement

public theorem l34_autModel :
    AutModel CFSG.ComponentClassification.PSL3Four.S CFSG.ComponentClassification.PSL3Four.R := by
  obtain ⟨E, hE, -⟩ := full_automorphism_action
  refine
    { le := S_le_R
      conj_mem := fun x hx p hp => conj_mem_S hx hp
      surj := fun α => ?_
      inj := fun x hx hc => ?_ }
  · refine ⟨((E.symm α : ↥CFSG.ComponentClassification.PSL3Four.R) : Equiv.Perm (Fin 42)),
      (E.symm α).2, fun p => ?_⟩
    have := hE (E.symm α) p
    rw [MulEquiv.apply_symm_apply] at this
    exact this
  · have hx' : x ∈ Subgroup.centralizer
        (CFSG.ComponentClassification.PSL3Four.S : Set (Equiv.Perm (Fin 42))) ⊓
        CFSG.ComponentClassification.PSL3Four.R :=
      ⟨Subgroup.mem_centralizer_iff.2 (fun p hp => (hc p hp).symm), hx⟩
    rw [centralizer_S_inf_R, Subgroup.mem_bot] at hx'
    exact hx'

end CFSG.GH74.GLS.IVK
