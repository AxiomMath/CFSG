module

public import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.Action.End
import Mathlib.GroupTheory.GroupAction.Defs

namespace CFSG.FeitThompson
set_option autoImplicit true
set_option maxSynthPendingDepth 3
variable {A : Type*} {P : Type*} [Group A] [Group P]

public theorem apply_zpow_eq_self (φ : A →* MulAut P) {a : A} {x : P} (h : φ a x = x) (k : ℤ) :
    φ (a ^ k) x = x := by
  have hmem : φ a ∈ MulAction.stabilizer (MulAut P) x := h
  have h2 := (MulAction.stabilizer (MulAut P) x).zpow_mem hmem k
  rw [map_zpow]
  exact h2

end CFSG.FeitThompson

namespace CFSG

public theorem zpow_apply_eq_self {M : Type*} [Group M] {σ : MulAut M} {y : M} (h : σ y = y)
    (i : ℤ) : (σ ^ i) y = y := by
  have h1 : σ ∈ MulAction.stabilizer (MulAut M) y := h
  exact (MulAction.stabilizer (MulAut M) y).zpow_mem h1 i

end CFSG
