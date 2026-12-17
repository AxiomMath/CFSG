module

public import CFSG.Foundations.Basic
public import CFSG.Open.StandardComponentRecognitionMilestoneDefs
import CFSG.LocalAnalysis.ComponentClassification.AssemblyBPredicates

namespace CFSG.OddStandard.SmallF3.Omega
open Subgroup
open CFSG.Open (standardComponentIsStandard)
variable {G : Type} [Group G]

public theorem isQuasisimple_of_standard {X : Subgroup G} (hX : standardComponentIsStandard X) :
    IsQuasisimple X := by
  obtain ⟨hq, -⟩ := hX
  exact (ComponentClassification.AssemblyBPredicates.isQuasisimple_iff_native X).1 hq

end CFSG.OddStandard.SmallF3.Omega
