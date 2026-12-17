module

public import Init.Core
public import Init.Data.Cast
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Mathlib.Basic.Complex.Basic
public import Mathlib.GroupTheory.Index

/-!
# Supplementary lemmas for `Mathlib.Analysis.Complex.Basic`

Lemmas about notions from `Mathlib.Analysis.Complex.Basic` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem index_ne_zero' {K : Type*} [Group K] [Finite K] (H : Subgroup K) :
    (H.index : ℂ) ≠ 0 := by
  exact_mod_cast (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite).ne'

end CFSG
