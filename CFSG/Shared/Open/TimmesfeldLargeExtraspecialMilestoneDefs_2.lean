module

public import CFSG.Open.TimmesfeldLargeExtraspecialMilestoneDefs
import CFSG.Dihedral.DisconnectedInvolutionGraph.OddCore

namespace CFSG.GF2Type.Smith1979.W4O83
open Subgroup
open CFSG.Open

public theorem odd_card_timmesfeldOddCore (K : Type*) [Group K] [Finite K] :
    Odd (Nat.card (timmesfeldOddCore K)) :=
  CFSG.DisconnectedInvolutionGraph.Helpers.oddCore_odd (G := K)

end CFSG.GF2Type.Smith1979.W4O83
