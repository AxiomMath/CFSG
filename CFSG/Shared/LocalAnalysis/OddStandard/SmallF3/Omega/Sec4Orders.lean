module

public import CFSG.LocalAnalysis.OddStandard.SmallF3.Omega.Sec5Defs
import CFSG.LocalAnalysis.OddStandard.SmallF3.Omega.Sec4Orders

namespace CFSG.OddStandard.SmallF3.Omega
open Subgroup
open scoped commutatorElement
variable {G : Type} [Group G]

public theorem sec5o_oddCoreIn_le_centerIn [Finite G] {L : Subgroup G} (hL : IsOm6Z2 L) :
    oddCoreIn L ≤ centerIn L := by
  have hne : oddCore L ≠ ⊤ := sec5_oddCore_ne_top_of_twoU43 hL.2
  have hle : oddCore L ≤ center L := oddCore_le_center_of_isQuasisimple hL.1 hne
  unfold oddCoreIn centerIn CFSG.inSubgroup
  exact Subgroup.map_mono hle

end CFSG.OddStandard.SmallF3.Omega
