module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.RingTheory.SimpleRing.Principal

/-!
# Supplementary lemmas for `Mathlib.Algebra.Polynomial.GroupRingAction`

Lemmas about notions from `Mathlib.Algebra.Polynomial.GroupRingAction` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

open Polynomial in
theorem exists_eval_ne_zero_fin {F : Type} [Field F] [Finite F] (f : F[X]) (hf : f ≠ 0)
    (h : f.natDegree < Nat.card F) : ∃ s : F, f.eval s ≠ 0 := by
  apply Polynomial.exists_eval_ne_zero_of_natDegree_lt_card f hf
  rw [← Nat.cast_card]
  exact_mod_cast h

end CFSG
