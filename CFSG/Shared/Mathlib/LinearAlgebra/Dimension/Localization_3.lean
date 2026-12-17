module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Dimension.Localization

namespace CFSG
open Module
variable {E : Type*} {F : Type*} [AddCommGroup E] [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E] [AddCommGroup F] [Module (ZMod 2) F]

public theorem finrank_map_add_finrank_inf_ker_of (f : E →ₗ[ZMod 2] F) (U : Submodule (ZMod 2) E) :
    finrank (ZMod 2) (U.map f) + finrank (ZMod 2) ↥(U ⊓ LinearMap.ker f) =
      finrank (ZMod 2) U := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (f.domRestrict U)
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at h1
  rw [← h1, ← Submodule.map_comap_subtype, Submodule.finrank_map_subtype_eq]

end CFSG
