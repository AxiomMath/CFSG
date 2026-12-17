module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Group.Nat.Defs
public import Mathlib.Algebra.Ring.Hom.Defs

/-!
# Supplementary lemmas for `Mathlib.Tactic.CancelDenoms.Core`

Lemmas about notions from `Mathlib.Tactic.CancelDenoms.Core` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

section

variable {K : Type} [Field K] {σ : K →+* K}

theorem pow_apply_eq_pow {q : ℕ} (hσ : ∀ c, σ c = c ^ q) (k : ℕ) (c : K) :
    (σ ^ k) c = c ^ (q ^ k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', RingHom.coe_mul, Function.comp_apply, ih, hσ, ← pow_mul, pow_succ]

end

end CFSG
