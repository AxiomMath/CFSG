module

public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Tactic.Group
import CFSG.Mathlib.GroupTheory.OrderOfElement
import CFSG.Shared.Mathlib.GroupTheory.OrderOfElement

public section

namespace CFSG.StandardType.RCKK1II

theorem rckTriP_zpowers_eq_of_involution {G : Type*} [Group G] {x y : G}
    (hx2 : x * x = 1) (hx1 : x ≠ 1) (hy : y ∈ Subgroup.zpowers x) (hy1 : y ≠ 1) : y = x := by
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hy
  have hxord : orderOf x = 2 := GH74.GLS.SP.Local.orderOf_two_of hx1 hx2
  have h1 : x ^ (k % 2) = x ^ k := by
    have h := zpow_mod_orderOf x k
    rw [hxord] at h
    exact h
  rw [← h1] at hk
  rcases Int.emod_two_eq_zero_or_one k with h | h
  · rw [h, zpow_zero] at hk
    exact absurd hk.symm hy1
  · rw [h, zpow_one] at hk
    exact hk.symm

end CFSG.StandardType.RCKK1II
