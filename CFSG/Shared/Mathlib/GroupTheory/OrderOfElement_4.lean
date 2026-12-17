module

public import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Computability.Reduce
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.GCD

namespace CFSG
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem zpow_eq_one_or_eq {v : G} (hv : v * v = 1) (k : ℤ) : v ^ k = 1 ∨ v ^ k = v := by
  have hv2 : v ^ (2 : ℤ) = 1 := by rw [zpow_two, hv]
  obtain ⟨n, rfl | rfl⟩ := Int.even_or_odd' k
  · left; rw [zpow_mul, hv2, one_zpow]
  · right; rw [zpow_add, zpow_mul, hv2, one_zpow, one_mul, zpow_one]

end CFSG
