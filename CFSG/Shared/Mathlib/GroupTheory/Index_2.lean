module

public import CFSG.FeitThompson.Definitions.NormalInducedCharacterFamily
public import Mathlib.GroupTheory.Index
import Mathlib.Algebra.Torsor.Defs

namespace CFSG.FeitThompson.SolvableNormalLayer

public theorem indClassFun_one_eq_index {L : Type*} [Group L] [Fintype L] (K : Subgroup L)
    {θ : K → ℂ} (hθ : θ 1 = 1) : indClassFun K θ 1 = (K.index : ℂ) := by
  have hK : (Nat.card K : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  rw [indClassFun_one, hθ, mul_one, div_eq_iff hK, ← Nat.cast_mul, mul_comm,
    Subgroup.card_mul_index]

end CFSG.FeitThompson.SolvableNormalLayer
