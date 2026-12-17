module

public import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Int
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.GCD

namespace CFSG
open scoped IsMulCommutative
variable {K : Type} [Group K]

public theorem pow_mod_four {ρ : K} (hρ : ρ ^ 4 = 1) (n : ℕ) : ρ ^ (n % 4) = ρ ^ n := by
  conv_rhs => rw [← Nat.mod_add_div n 4, pow_add, pow_mul, hρ, one_pow, mul_one]

end CFSG
