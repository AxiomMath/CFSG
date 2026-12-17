module

public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.List.Basic
public import Init.Data.Nat.Basic
public import Init.Data.Nat.Lemmas
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity.Basic

/-!
# Supplementary lemmas for `Mathlib.Data.List.SplitLengths`

Lemmas about notions from `Mathlib.Data.List.SplitLengths` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

lemma l2Order_strictMono :
    StrictMono (fun m : ℕ => 2 ^ m * ((2 ^ m) ^ 2 - 1)) := by
  refine strictMono_nat_of_lt_succ fun m => ?_
  have h1 : 2 ^ m < 2 ^ (m + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have h2 : (2 ^ m) ^ 2 - 1 < (2 ^ (m + 1)) ^ 2 - 1 := by
    have h3 : (2 ^ m) ^ 2 < (2 ^ (m + 1)) ^ 2 := by
      rw [← pow_mul, ← pow_mul]
      exact Nat.pow_lt_pow_right (by norm_num) (by omega)
    have hpos : 0 < (2 ^ m) ^ 2 := by positivity
    exact Nat.sub_lt_sub_right (by omega) h3
  exact Nat.mul_lt_mul'' h1 h2

end CFSG
