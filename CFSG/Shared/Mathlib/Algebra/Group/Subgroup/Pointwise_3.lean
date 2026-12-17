module

public import Mathlib.Algebra.Group.Subgroup.Pointwise

namespace CFSG.FeitThompson
open Pointwise
set_option autoImplicit true
set_option maxSynthPendingDepth 3
variable {G : Type*} [Group G]

public theorem mem_conj_smul_iff {l x : G} {X : Subgroup G} :
    x ∈ MulAut.conj l • X ↔ l⁻¹ * x * l ∈ X := by
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
  simp [MulAut.smul_def, mul_assoc]

end CFSG.FeitThompson
