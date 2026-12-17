module

public import CFSG.FeitThompson.Definitions.NormalInducedCharacterFamily
public import Mathlib.GroupTheory.Index
import CFSG.FeitThompson.Representations.ClassFunctionInnerProductNorms
import Mathlib.GroupTheory.Complement

namespace CFSG.FeitThompson
set_option autoImplicit true
set_option maxSynthPendingDepth 3
variable {L : Type*} [Group L] {P : Subgroup L} [Fintype L]

public theorem indClassFun_apply_one (P : Subgroup L) (θ : P → ℂ) :
    indClassFun P θ 1 = (P.index : ℂ) * θ 1 := by
  rw [indClassFun_one]
  congr 1
  have hcard : (Nat.card P : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  field_simp
  rw [← Nat.cast_mul, Subgroup.card_mul_index]

end CFSG.FeitThompson
