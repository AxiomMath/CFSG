module

public import Mathlib.Algebra.Group.Commutator
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Tactic.Group
import CFSG.Mathlib.Data.Nat.Choose.Cast

public section

namespace CFSG.AGLEmbedding.ThompsonGen

open scoped commutatorElement

theorem mul_pow_prime_of_commutator {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {G : Type*} [Group G]
    {x y : G} (hcx : Commute ⁅y, x⁆ x) (hcy : Commute ⁅y, x⁆ y) (hc : ⁅y, x⁆ ^ p = 1) :
    (x * y) ^ p = x ^ p * y ^ p := by
  have hyx : y * x = x * y * ⁅y, x⁆ :=
    calc y * x = ⁅y, x⁆ * x * y := by rw [commutatorElement_def]; group
      _ = x * ⁅y, x⁆ * y := by rw [hcx.eq]
      _ = x * y * ⁅y, x⁆ := by rw [mul_assoc, hcy.eq, ← mul_assoc]
  rw [mul_pow_class_two hyx hcx hcy p]
  have hp3 : 2 < p := lt_of_le_of_ne hp.two_le (Ne.symm hp2)
  obtain ⟨m, hm⟩ := hp.dvd_choose_self (by norm_num : 2 ≠ 0) hp3
  rw [hm, pow_mul, hc, one_pow, mul_one]

end CFSG.AGLEmbedding.ThompsonGen
