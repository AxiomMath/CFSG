module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Ring.Nat
public import Mathlib.Algebra.Ring.Int.Defs
public import Mathlib.Order.SuccPred.Nat

/-!
# Supplementary lemmas for `Mathlib.RingTheory.FilteredAlgebra.Basic`

Lemmas about notions from `Mathlib.RingTheory.FilteredAlgebra.Basic` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem sum_range_map (f : ℕ → ℤ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

theorem sum_zipWith_mul (v w : List ℤ) :
    (List.zipWith (· * ·) v w).sum = ∑ j ∈ Finset.range w.length, v.getD j 0 * w.getD j 0 := by
  induction v generalizing w with
  | nil => simp
  | cons a v ih =>
    cases w with
    | nil => simp
    | cons b w =>
      rw [List.zipWith_cons_cons, List.sum_cons, ih, List.length_cons, Finset.sum_range_succ']
      simp [add_comm]

end CFSG
