module

public import Init.Data.Cast
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Mathlib.RingTheory.Polynomial.Basic

/-!
# Supplementary lemmas for `Mathlib.Algebra.Polynomial.Coeff`

Lemmas about notions from `Mathlib.Algebra.Polynomial.Coeff` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

section

open Polynomial
variable {K : Type} [Field K] [CharP K 2]

theorem poly_two : (2 : K[X]) = 0 := by exact_mod_cast CharP.cast_eq_zero K[X] 2

end

end CFSG
