module

public import CFSG.SignalizerFunctorTheorem.Glauberman.Basic
import CFSG.LocalAnalysis.SignalizerFunctor.InvariantSylowAmbient

namespace CFSG.SignalizerFunctorTheorem.Glauberman.Steps678
open CFSG.SignalizerFunctor.Helpers
variable {G : Type*} [Group G] [Finite G]

public theorem le_normalizer_primeCoreIn (π : Set ℕ) {B H : Subgroup G}
    (h : B ≤ Subgroup.normalizer (H : Set G)) :
    B ≤ Subgroup.normalizer (primeCoreIn π H : Set G) := by
  let _ := prime_set_core_characteristic (GroupType := H) π
  exact characteristic_subgroup_map_normalized B H h (primeSetCore (GroupType := H) π)

end CFSG.SignalizerFunctorTheorem.Glauberman.Steps678
