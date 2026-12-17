module

public import CFSG.GH74.Generic.S3.Defs
import CFSG.GH74.GLS.TwoThin.Bridge

namespace CFSG.GH74.Generic.BProg.B1.PilotS5
open CFSG
open CFSG.GH74
open CFSG.GH74.GLS
open CFSG.GH74.Generic
open CFSG.GH74.Generic.S3
open Subgroup
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

public theorem hat_equiv_imgBar {x : G} {K : Subgroup G} (hK : IsPCompIn 2 (centralizer ({x} : Set G)) K) :
    Nonempty ((↥K ⧸ pPrimeCore 2 ↥K) ≃* ↥(imgBar x K)) := by
  obtain ⟨hKC, Kb, -, hsub, -⟩ := hK
  obtain ⟨e1⟩ := TwoThin.hat_equiv_subgroupOf hKC
  obtain ⟨e2⟩ := TwoThin.hat_equiv_map (M := K.subgroupOf (centralizer ({x} : Set G))) hsub
  exact ⟨e1.trans e2⟩

end CFSG.GH74.Generic.BProg.B1.PilotS5

namespace CFSG.GH74.Generic.BProg.B3.S3Fusion
open CFSG
open CFSG.GH74
open CFSG.GH74.GLS
open CFSG.GH74.Generic
open CFSG.GH74.Generic.S3
open Subgroup
open scoped Pointwise
variable {G : Type} [Group G] [Finite G]

public theorem isComponent_imgBar {x : G} {K : Subgroup G}
    (hK : GLS.IsPCompIn 2 (centralizer ({x} : Set G)) K) : IsComponent (S3.imgBar x K) :=
  TwoThin.isComponent_map_barMk (TwoThin.isPCompIn_two_iff.mp hK).2

end CFSG.GH74.Generic.BProg.B3.S3Fusion
