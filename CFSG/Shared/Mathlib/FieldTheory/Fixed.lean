module

public import Mathlib.FieldTheory.Fixed

namespace CFSG.StandardType.OrdPFieldNs
variable {K : Type} [Field K]

public theorem mem_fixed_of_fixed {σ : K ≃+* K} {a : K} (ha : σ a = a) :
    a ∈ FixedPoints.subfield (Subgroup.zpowers σ) K := by
  intro g
  have hst : σ ∈ MulAction.stabilizer (K ≃+* K) a := ha
  exact Subgroup.zpowers_le.mpr hst g.2

end CFSG.StandardType.OrdPFieldNs
