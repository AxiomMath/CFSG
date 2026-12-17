module

public import CFSG.FeitThompson.Definitions.NormalInducedCharacterFamily
public import CFSG.FeitThompson.Representations.ClassFunctionInductionTransitivity
import CFSG.FeitThompson.Representations.FrobeniusReciprocityClassFunctions

namespace CFSG.FeitThompson.AbelianInertiaBlock
set_option autoImplicit true
set_option maxSynthPendingDepth 3
variable {L : Type*} [Group L] [Fintype L]

public theorem inductionTransitivity_indClassFun_eq (K : Subgroup L) (θ : K → ℂ) :
    InductionTransitivity.indClassFun K θ = indClassFun K θ := by
  classical
  funext y
  rw [InductionTransitivity.indClassFun_apply, indClassFun_eq_sum_extendByZero]
  refine congrArg _ (Finset.sum_congr rfl fun x _ => ?_)
  by_cases hx : x⁻¹ * y * x ∈ K
  · rw [InductionTransitivity.extendByZero_of_mem _ _ hx, extendByZero_apply_dite, dite_eq_left hx]
  · rw [InductionTransitivity.extendByZero_of_notMem _ _ hx, extendByZero_of_notMem _ _ hx]

end CFSG.FeitThompson.AbelianInertiaBlock
