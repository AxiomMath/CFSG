module

public import CFSG.GH74.GLS.Basic
import CFSG.GroupTheory.LocalCores.Components

namespace CFSG.RankThree.PartTwo.Sec15.Sylow155R1
open CFSG.GH74.GLS
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem normalizer_le_normalizer_pPrimeCoreOf_two (H : Subgroup G) :
    Subgroup.normalizer (H : Set G) ≤ Subgroup.normalizer (pPrimeCoreOf 2 H : Set G) :=
  Holt.General.NoRelevant.normalizer_le_normalizer_map (pPrimeCore 2 ↥H)

end CFSG.RankThree.PartTwo.Sec15.Sylow155R1

namespace CFSG.GH74.E2
open Subgroup
open CFSG.GH74.GLS
variable {G : Type*} [Group G]

public theorem isCompIn_mono {A B K : Subgroup G} (h : IsCompIn A K) (hKB : K ≤ B) (hBA : B ≤ A) :
    IsCompIn B K := by
  refine ⟨hKB, ?_⟩
  have h1 : CFSG.IsComponent ((K.subgroupOf A).subgroupOf (B.subgroupOf A)) :=
    CFSG.LocalCores.component_overgroup h.2 (Subgroup.subgroupOf_mono A hKB)
  exact (LU.Local.isComponent_subgroupOf_iff' hBA).1 h1

end CFSG.GH74.E2

namespace CFSG.GH74.Generic.BProg.B2.PuL4Inner
open Subgroup
open CFSG
open CFSG.GH74.GLS

public theorem isCompIn_map_mulEquiv {A B : Type*} [Group A] [Group B] (φ : A ≃* B) {C S : Subgroup A}
    (h : IsCompIn C S) : IsCompIn (C.map φ.toMonoidHom) (S.map φ.toMonoidHom) := by
  refine ⟨Subgroup.map_mono h.1, ?_⟩
  let ψ : ↥C ≃* ↥(C.map φ.toMonoidHom) := C.equivMapOfInjective φ.toMonoidHom φ.injective
  have h1 := CFSG.LocalCores.isComponent_map_mulEquiv ψ h.2
  convert h1 using 1
  ext x
  constructor
  · intro hx
    obtain ⟨s, hs, hsx⟩ := Subgroup.mem_map.1 (Subgroup.mem_subgroupOf.1 hx)
    obtain ⟨c, hc, hcx⟩ := Subgroup.mem_map.1 x.2
    have hsc : s = c := φ.injective (hsx.trans hcx.symm)
    subst hsc
    refine Subgroup.mem_map.2 ⟨⟨s, hc⟩, Subgroup.mem_subgroupOf.2 hs, Subtype.ext ?_⟩
    exact hsx
  · intro hx
    obtain ⟨y, hy, hyx⟩ := Subgroup.mem_map.1 hx
    refine Subgroup.mem_subgroupOf.2 (Subgroup.mem_map.2 ⟨(y : A), Subgroup.mem_subgroupOf.1 hy, ?_⟩)
    have := congrArg Subtype.val hyx
    exact this

end CFSG.GH74.Generic.BProg.B2.PuL4Inner
