module

public import CFSG.GH74.GLS.C3.Layer1.EvenSetup
import CFSG.GH74.GLS.C3.Layer1.BackBasic

namespace CFSG.GH74.GLS.EvenSel
open Subgroup
open CFSG
open CFSG.GH74.GLS
variable {G : Type} [Group G] [Finite G] {x : G} {K : Subgroup G} {T : Subgroup G} {Q : Subgroup G}

public theorem x_mem_Q (hs : EvenSel x K T Q) : x ∈ Q := by
  rw [hs.hQ]
  refine ⟨?_, ?_⟩
  · exact C3.Layer1.Back.mem_of_isSylowOf_of_central hs.sylowT (mem_centralizer_singleton_iff.2 rfl)
      (fun _ hs' => mem_centralizer_singleton_iff.1 hs') hs.terminal.1
  · refine ⟨mem_centralizer_singleton_iff.2 rfl, ?_⟩
    refine C3.Layer1.Back.mem_centralizerSection_of_centralizes ?_ (by
      intro k hk
      exact (Stage2.Bender.Thm2.L128.pPrimeCoreOf_le K) hk)
    intro k hk
    exact (mem_centralizer_singleton_iff.1 (hs.K_le_C hk)).symm

end CFSG.GH74.GLS.EvenSel
