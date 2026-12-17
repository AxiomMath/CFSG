module

public import CFSG.Open.StandardComponentRecognitionMilestoneDefs
import CFSG.Dihedral.DisconnectedInvolutionGraph.OddCore
public import CFSG.GroupTheory.PCore.Defs
import CFSG.Assembly.ComponentTypeDefs

public section

namespace CFSG.LocalAnalysis.EvenBN.Common

open Subgroup CFSG.Open
open scoped commutatorElement

variable {H : Type*} [Group H]

theorem standardComponentOddCore_eq_oddCore (H : Type*) [Group H] :
    standardComponentOddCore H = CFSG.oddCore H := by
  unfold standardComponentOddCore CFSG.oddCore
  rfl

end CFSG.LocalAnalysis.EvenBN.Common
