module

public import Mathlib.GroupTheory.GroupAction.Quotient

namespace CFSG
variable {G : Type*} [Group G] {M : Subgroup G}

public theorem smul_coe_eq_iff {a x : G} : a • (x : G ⧸ M) = x ↔ x⁻¹ * a * x ∈ M := by
  rw [MulAction.Quotient.smul_coe, smul_eq_mul, QuotientGroup.eq]
  constructor
  · intro h
    simpa [mul_assoc] using M.inv_mem h
  · intro h
    simpa [mul_assoc] using M.inv_mem h

end CFSG

namespace CFSG.EvenSporadicStandard.RuStd
open Subgroup
open MulAction
open scoped Classical
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem smul_mk_eq_iff (K : Subgroup G) (z t : G) :
    z • (QuotientGroup.mk t : G ⧸ K) = QuotientGroup.mk t ↔ t⁻¹ * z * t ∈ K := by
  rw [← K.inv_mem_iff, show z • (QuotientGroup.mk t : G ⧸ K) = QuotientGroup.mk (z * t) from rfl,
    QuotientGroup.eq]
  simp [mul_assoc]

end CFSG.EvenSporadicStandard.RuStd
