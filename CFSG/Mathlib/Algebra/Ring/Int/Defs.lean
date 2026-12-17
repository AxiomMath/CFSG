module

public import Mathlib.Tactic.Ring.RingNF

/-!
# Supplementary lemmas for `Mathlib.Algebra.Ring.Int.Defs`

Lemmas about notions from `Mathlib.Algebra.Ring.Int.Defs` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem levTwoS3b_foldl_add_eq_sum : ∀ (l : List ℤ) (a : ℤ), l.foldl (· + ·) a = a + l.sum
  | [], a => by simp
  | b :: l, a => by
      rw [List.foldl_cons, levTwoS3b_foldl_add_eq_sum l (a + b), List.sum_cons]
      ring

end CFSG
