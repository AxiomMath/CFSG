module

public import CFSG.GH74.GLS.Basic
import CFSG.ClassicalInvolution.LBalance.Main
import CFSG.LocalAnalysis.ComponentClassification.UnbalancedGSAFixedLayerPComponent

namespace CFSG.GH74.GLS.Stage2.Signalizer.L52Two.I1
open Subgroup
open CFSG
open CFSG.GH74
open CFSG.GH74.GLS
open CFSG.GH74.GLS.Stage2.Local
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

public theorem pLayerOf_inf_centralizer_le {H U : Subgroup G} (hUH : U ≤ H) (hU2 : IsPGroup 2 ↥U) :
    pLayerOf 2 (H ⊓ centralizer (U : Set G)) ≤ pLayerOf 2 H := by
  rw [P34.pLayerOf_eq_map_P34, P34.pLayerOf_eq_map_P34]
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set A' : Subgroup ↥H := U.subgroupOf H with hA'
  have hA'2 : IsPGroup 2 ↥A' := hU2.comap_of_injective H.subtype H.subtype_injective
  have hbal := ClassicalInvolution.l2PrimeBalance ↥H A' hA'2
  set Z : Subgroup ↥H := centralizer (A' : Set ↥H) with hZ
  have hZmap : Z.map H.subtype = H ⊓ centralizer (U : Set G) := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine Subgroup.mem_inf.mpr ⟨z.2, Subgroup.mem_centralizer_iff.mpr fun a ha => ?_⟩
      exact congrArg Subtype.val (Subgroup.mem_centralizer_iff.mp hz ⟨a, hUH ha⟩ ha)
    · intro hx
      obtain ⟨hxH, hxC⟩ := Subgroup.mem_inf.mp hx
      refine ⟨⟨x, hxH⟩, Subgroup.mem_centralizer_iff.mpr fun a ha => ?_, rfl⟩
      exact Subtype.ext (Subgroup.mem_centralizer_iff.mp hxC (a : G) ha)
  let e : ↥Z ≃* ↥(H ⊓ centralizer (U : Set G)) :=
    (Z.equivMapOfInjective H.subtype H.subtype_injective).trans (MulEquiv.subgroupCongr hZmap)
  have hlayer := ComponentClassification.UnbalancedGS.FixedLayerPComponent.map_pLayer_mulEquiv 2 e
  have key : (pLayer ↥(H ⊓ centralizer (U : Set G)) 2).map (H ⊓ centralizer (U : Set G)).subtype =
      ((pLayer ↥Z 2).map Z.subtype).map H.subtype := by
    rw [← hlayer, Subgroup.map_map, Subgroup.map_map]
    congr 1
  rw [key]
  exact Subgroup.map_mono hbal

end CFSG.GH74.GLS.Stage2.Signalizer.L52Two.I1
