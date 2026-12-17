module

public import CFSG.Foundations.Basic
import CFSG.GroupTheory.LocalCores.Components

namespace CFSG.ComponentClassification.Asc75T4

public theorem layer_normal (H : Type*) [Group H] [Finite H] : (CFSG.layer H).Normal := by
  have := CFSG.LocalCores.layer_characteristic (G := H)
  infer_instance

end CFSG.ComponentClassification.Asc75T4

namespace CFSG.ComponentClassification.AS76b
open Subgroup
variable {G : Type} [Group G]

public theorem generalizedFitting_normal : (CFSG.generalizedFitting G).Normal :=
  (CFSG.LocalCores.generalized_fitting_characteristic (G := G)).2

end CFSG.ComponentClassification.AS76b
