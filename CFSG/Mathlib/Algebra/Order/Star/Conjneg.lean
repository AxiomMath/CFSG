module

public import Init.Core
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.SimpLemmas
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Ring.Aut
public import Mathlib.Tactic.Ring.RingNF

/-!
# Supplementary lemmas for `Mathlib.Algebra.Order.Star.Conjneg`

Lemmas about notions from `Mathlib.Algebra.Order.Star.Conjneg` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

section

variable {F : Type} [Field F]

theorem iterate_mul_apply (σ : F ≃+* F) (l : F) (j : ℕ) (t : F) :
    (fun x => l * σ x)^[j] t = (∏ i ∈ Finset.range j, (σ ^ i) l) * (σ ^ j) t := by
  induction j generalizing t with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply, ih, Finset.prod_range_succ, pow_succ]
    simp only [RingAut.mul_apply, map_mul]
    ring

end

end CFSG
