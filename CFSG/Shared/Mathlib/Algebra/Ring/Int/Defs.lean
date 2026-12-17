module

public import Init.Data.Int.Basic
import Mathlib.Algebra.Ring.Int.Defs

namespace CFSG.LieType.Universal.Spin

public theorem sign_mul {u : ℤ} (hu : u = 1 ∨ u = -1) (c : ℤ) (hc : c = 1 ∨ c = -1) :
    c * u = 1 ∨ c * u = -1 := by
  rcases hc with rfl | rfl <;> rcases hu with rfl | rfl <;> simp

end CFSG.LieType.Universal.Spin
