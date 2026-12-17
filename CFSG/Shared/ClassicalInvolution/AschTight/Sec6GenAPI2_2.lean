module

public import CFSG.ClassicalInvolution.AschTight.Sec19Targets2
import CFSG.ClassicalInvolution.Asc77.AscE184Sub
import CFSG.ClassicalInvolution.AschTight.Sec6GenAPI2

namespace CFSG.ClassicalInvolution.Asc77.T3CII
open CFSG.ClassicalInvolution
open CFSG.ClassicalInvolution.Generic
open CFSG.ClassicalInvolution.Asc77
open CFSG.ClassicalInvolution.Disconnected.AschTight
open scoped commutatorElement
set_option linter.unusedSectionVars false
variable {G : Type} [Group G] [Finite G] {Ω : Set (Subgroup G)}

public theorem omegaStarNbr_subgroupOf_gen (hΩ : HypOmegaGen Ω) {Y K J : Subgroup G} (hKY : K ≤ Y)
    (hJY : J ≤ Y) (h : J ∈ omegaStarNbr Ω K) :
    J.subgroupOf Y ∈ omegaStarNbr (restrictFamily Ω Y) (K.subgroupOf Y) := by
  obtain ⟨hJ, hne, U, hU, hUJ, hUN⟩ := h
  obtain ⟨R, hR, hUR, hcyc, hidx⟩ := id hU
  obtain ⟨J₁, hJ₁, hRJ₁⟩ := exists_isSylow2In_of_mem_RSet hR
  have hJ₁J : J₁ = J := Sec6Gen.eq_of_mem_USet hΩ hU hJ₁ hJ (hUR.trans hRJ₁.1) hUJ
  subst hJ₁J
  have hUY : U ≤ Y := hUJ.trans hJY
  have hRY : R ≤ Y := hRJ₁.1.trans hJY
  refine ⟨subgroupOf_mem_restrictFamily hJ₁ hJY, subgroupOf_ne_of_ne hKY hJY hne, U.subgroupOf Y,
    ⟨R.subgroupOf Y, mem_RSet_restrict hJ₁ hJY hRJ₁, Subgroup.subgroupOf_mono Y hUR, ?_, ?_⟩,
    Subgroup.subgroupOf_mono Y hUJ, fun x hx => ?_⟩
  · exact (MulEquiv.isCyclic (Subgroup.subgroupOfEquivOfLe hUY)).mpr hcyc
  · rw [← Subgroup.relIndex_map_map_of_injective _ _ Y.subtype_injective,
      Subgroup.map_subgroupOf_eq_of_le hUY, Subgroup.map_subgroupOf_eq_of_le hRY]
    exact hidx
  · exact (mem_normalizer_subgroupOf_iff hKY).mp (hUN (Subgroup.mem_subgroupOf.mp hx))

end CFSG.ClassicalInvolution.Asc77.T3CII
