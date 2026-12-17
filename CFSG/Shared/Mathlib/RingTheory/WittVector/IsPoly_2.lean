module

public import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.NormNum.NatFactorial
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar

namespace CFSG.EvenSporadicStandard.Induction.Thm54Reach

public theorem three_dvd_factorial_div_two {k : ℕ} (hk : 5 ≤ k) : 3 ∣ k.factorial / 2 := by
  have h6 : 6 ∣ k.factorial := by
    rcases Nat.lt_or_ge k 6 with hk5 | hk6
    · have : k = 5 := by omega
      subst this
      norm_num
    · exact Nat.dvd_factorial (m := 6) (n := k) (by norm_num) hk6
  obtain ⟨t, ht⟩ := h6
  refine ⟨t, ?_⟩
  rw [ht, show 6 * t = 2 * (3 * t) by ring]
  exact Nat.mul_div_right (3 * t) (by norm_num)

end CFSG.EvenSporadicStandard.Induction.Thm54Reach
