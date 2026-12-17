module

public import Mathlib.GroupTheory.OrderOfElement
import CFSG.Mathlib.Algebra.Group.Subgroup.Finite

public section

namespace CFSG

namespace FiveTransitive.CoprimeAutomorphismDisplacement

theorem eq_one_of_quotient
    {G : Type*} [Group G] (N : Subgroup G) [N.Normal] [Finite N]
    (a : MulAut G) (k : ℕ) (hak : a ^ k = 1)
    (hcop : k.Coprime (Nat.card N))
    (hfix : ∀ z ∈ N, a z = z)
    (hquot : ∀ x : G, (QuotientGroup.mk' N) (a x) = (QuotientGroup.mk' N) x) :
    a = 1 := by
  apply eq_one_of_fixed_displacement N a k hak hcop hfix
  intro x
  apply (QuotientGroup.eq_one_iff _).mp
  change (QuotientGroup.mk' N) (x⁻¹ * a x) = 1
  rw [map_mul,map_inv,hquot]
  simp

end FiveTransitive.CoprimeAutomorphismDisplacement

end CFSG
