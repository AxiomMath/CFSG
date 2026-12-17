module

public import CFSG.FeitThompson.Local.QuadraticActionsDescendSections

namespace CFSG.FeitThompson
open Subgroup
set_option autoImplicit true
set_option maxSynthPendingDepth 3
variable {R : Type*} {A : Type*} [Group R] [Group A]

public theorem _root_.CFSG.FeitThompson.isInvariantSubgroup_of_forall_apply_mem {ρ : A →* MulAut R} {N : Subgroup R}
    (h : ∀ b : A, ∀ v ∈ N, ρ b v ∈ N) : IsInvariantSubgroup ρ N := by
  rw [isInvariantSubgroup_iff_forall_map_eq]
  refine fun b => le_antisymm ?_ ?_
  · rintro x ⟨v, hv, rfl⟩
    exact h b v hv
  · intro v hv
    refine ⟨ρ b⁻¹ v, h b⁻¹ v hv, ?_⟩
    change ρ b (ρ b⁻¹ v) = v
    rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply]

end CFSG.FeitThompson
