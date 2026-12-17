module

public import Init.Core
public import Init.Data.Cast
public import Init.Data.Zero
public import Init.SimpLemmas
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Semisimple

/-!
# Supplementary lemmas for `Mathlib.Analysis.InnerProductSpace.Semisimple`

Lemmas about notions from `Mathlib.Analysis.InnerProductSpace.Semisimple` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

lemma end_isSemisimple_of_pow_eq_one
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (f : Module.End ℂ V) {n : ℕ} (hn : n ≠ 0) (hpow : f ^ n = 1) :
    f.IsSemisimple := by
  refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero
    (p := ((Polynomial.X : Polynomial ℂ) ^ n - 1)) ?_ ?_
  · exact
      ((Polynomial.X_pow_sub_one_separable_iff (F := ℂ) (n := n)).2 (by
        exact_mod_cast hn)).squarefree
  · simp [map_sub, map_pow, Polynomial.aeval_X, hpow]

end CFSG
