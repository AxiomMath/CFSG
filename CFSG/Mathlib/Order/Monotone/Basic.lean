module

public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.Zero
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum.Ineq

/-!
# Supplementary lemmas for `Mathlib.Order.Monotone.Basic`

Lemmas about notions from `Mathlib.Order.Monotone.Basic` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem ordA_one_strictMono : StrictMono (fun k : ℕ => 2 * k * (k + 1) * (2 * k + 1)) := by
  apply strictMono_nat_of_lt_succ
  intro n
  show 2 * n * (n + 1) * (2 * n + 1) < 2 * (n + 1) * (n + 1 + 1) * (2 * (n + 1) + 1)
  nlinarith [Nat.zero_le n, sq_nonneg n]

end CFSG
