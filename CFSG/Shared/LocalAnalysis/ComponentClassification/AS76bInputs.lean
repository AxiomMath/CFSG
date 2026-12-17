module

public import CFSG.LocalAnalysis.ComponentClassification.AS76bInputs
import CFSG.Mathlib.Algebra.Group.Subgroup.Map

namespace CFSG.ComponentClassification.AS76b
open Subgroup
variable {G : Type} [Group G]

public theorem le_normalizer_oddCoreIn (K : Subgroup G) :
    K ≤ normalizer (oddCoreIn K : Set G) :=
  uc22s218_le_normalizer_map_subtype K _

end CFSG.ComponentClassification.AS76b
