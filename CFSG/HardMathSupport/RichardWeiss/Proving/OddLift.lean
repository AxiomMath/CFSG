module

public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Data.Nat.Factorization.Basic
import CFSG.Mathlib.Algebra.Group.Nat.Defs
import CFSG.Mathlib.GroupTheory.OrderOfElement
import CFSG.Shared.Mathlib.GroupTheory.OrderOfElement_3

public section

namespace CFSG.HardMathSupport.RichardWeiss.Proving

theorem sq_eq_inv_of_orderOf_eq_three {H : Type*} [Group H] {x : H} (h3 : orderOf x = 3) :
    x ^ 2 = x⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← pow_succ, show 2 + 1 = orderOf x by rw [h3]]
  exact pow_orderOf_eq_one x

theorem exists_odd_pow_two_pow_map_eq {G H : Type*} [Group G] [Finite G] [Group H] (θ : G →* H)
    {g : G} (h3 : orderOf (θ g) = 3) :
    ∃ k : ℕ, Odd (orderOf (g ^ 2 ^ k)) ∧ (θ (g ^ 2 ^ k) = θ g ∨ θ (g ^ 2 ^ k) = (θ g)⁻¹) := by
  obtain ⟨k, hk⟩ := AGLEmbeddingD2.GN.exists_pow_two_odd g
  refine ⟨k, hk, ?_⟩
  rw [map_pow, ← pow_mod_orderOf, h3]
  rcases two_pow_mod_three k with h | h
  · left
    rw [h, pow_one]
  · right
    rw [h, sq_eq_inv_of_orderOf_eq_three h3]

end CFSG.HardMathSupport.RichardWeiss.Proving

end
