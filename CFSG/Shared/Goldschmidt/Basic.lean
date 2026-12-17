module

public import CFSG.Goldschmidt.Basic
import CFSG.LocalAnalysis.ComponentClassification.OddCore

namespace CFSG.Goldschmidt.Ppp
open CFSG.Open
open scoped commutatorElement
variable {G : Type*} [Group G] [Finite G]

public theorem oddCoreOf_mono {M X : Subgroup G} (hMX : M ≤ X) (hMn : (M.subgroupOf X).Normal) :
    oddCoreOf M ≤ oddCoreOf X := by
  rintro _ ⟨m, hm, rfl⟩
  exact ⟨Subgroup.inclusion hMX m,
    (CFSG.ComponentClassification.OddCore.normal_step_mem_iff hMX m).mp hm, rfl⟩

end CFSG.Goldschmidt.Ppp
