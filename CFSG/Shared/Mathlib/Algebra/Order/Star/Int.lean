module

public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Tactic.IntervalCases

namespace CFSG

public theorem mem_zpowers_cube {G : Type*} [Group G] {c d : G} (hc : c ^ 3 = 1)
    (hd : d ∈ Subgroup.zpowers c) : d = 1 ∨ d = c ∨ d = c ^ 2 := by
  obtain ⟨k, hk⟩ := hd
  have hk' : d = c ^ k := hk.symm
  subst hk'
  have h1 : c ^ k = c ^ (k % 3) := zpow_eq_zpow_emod' k hc
  have h0 : 0 ≤ k % 3 := Int.emod_nonneg _ (by norm_num)
  have h3 : k % 3 < 3 := Int.emod_lt_of_pos _ (by norm_num)
  rw [h1]
  interval_cases (k % 3) <;> simp

end CFSG
