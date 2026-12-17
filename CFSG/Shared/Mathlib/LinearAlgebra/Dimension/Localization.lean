module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.RingTheory.LocalRing.Basic

namespace CFSG.HardMathSupport.Timmesfeld.DFour
open Module
open LinearMap
variable {K : Type*} {V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

public theorem finrank_map_add_finrank_inf_ker (f : V →ₗ[K] V) (W : Submodule K V) :
    finrank K (W.map f) + finrank K (W ⊓ ker f : Submodule K V) = finrank K W := by
  have h := LinearMap.finrank_range_add_finrank_ker (f.domRestrict W)
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at h
  rw [← h, ← Submodule.map_comap_subtype, Submodule.finrank_map_subtype_eq]

end CFSG.HardMathSupport.Timmesfeld.DFour
