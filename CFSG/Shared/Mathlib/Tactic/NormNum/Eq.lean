module

public import Init.Data.Int.Basic
import Mathlib.Tactic.NormNum.Eq

namespace CFSG.Semidihedral.FieldFactorOne.TableCoordinates

public theorem sign_ne_zero {δ : ℤ} (hδ : δ = 1 ∨ δ = -1) : δ ≠ 0 := by
  rcases hδ with rfl | rfl <;> norm_num

end CFSG.Semidihedral.FieldFactorOne.TableCoordinates
