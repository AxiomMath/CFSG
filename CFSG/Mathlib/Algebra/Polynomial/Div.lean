module

public import Init.Core
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.SimpLemmas
public import Mathlib.Algebra.AffineMonoid.UniqueSums
public import Mathlib.Algebra.Polynomial.RingDivision

/-!
# Supplementary lemmas for `Mathlib.Algebra.Polynomial.Div`

Lemmas about notions from `Mathlib.Algebra.Polynomial.Div` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

open scoped Matrix in
open Polynomial in
theorem ggB2c_rootMultiplicity_pow {R : Type*} [CommRing R] [IsDomain R]
    (P : R[X]) (hP : P ≠ 0) (a : R) (m : ℕ) :
    (P ^ m).rootMultiplicity a = m * P.rootMultiplicity a := by
  induction m with
  | zero => simp
  | succ n ih =>
      rw [pow_succ, Polynomial.rootMultiplicity_mul (mul_ne_zero (pow_ne_zero n hP) hP), ih,
        Nat.succ_mul]

end CFSG
