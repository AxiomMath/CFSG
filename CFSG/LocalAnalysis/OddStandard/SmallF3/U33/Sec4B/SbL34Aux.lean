module

public import CFSG.LocalAnalysis.OddStandard.SmallF3.U33.Sec4B.SbDefs
public import CFSG.LocalAnalysis.OddStandard.SmallF3.U33.Outside.OutAmbient
import CFSG.Shared.LocalAnalysis.OddStandard.SmallF3.U33.Sec4B.SbDefs

public section

namespace CFSG.OddStandard.SmallF3.HarrisU33.L34

open Subgroup

variable {G : Type} [Group G]

theorem normalizer_le_of_charIn {A B : Subgroup G} (hAB : CharIn A B) :
    normalizer (B : Set G) ≤ normalizer (A : Set G) := by
  intro h hh
  rw [Subgroup.mem_normalizer_iff]
  intro a
  refine ⟨fun ha => S4B.charIn_conj_mem hAB hh a ha, fun ha => ?_⟩
  have h2 := S4B.charIn_conj_mem hAB (inv_mem hh) _ ha
  simpa [mul_assoc] using h2

end CFSG.OddStandard.SmallF3.HarrisU33.L34
