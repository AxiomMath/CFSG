module

import Mathlib.Tactic.Group
public import Mathlib.Algebra.Group.Commute.Defs
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic.Bound.Init
import CFSG.Mathlib.Algebra.Group.Subgroup.Defs

public section

namespace CFSG.CGT.T75Q

variable {G : Type*} [Group G]

theorem mem_of_commutator_mem {N K : Subgroup G} [Finite K]
    (hN : ∀ a ∈ N, ∀ b ∈ N, a * b = b * a) (hKN : K ≤ N) {k : G}
    (hkN : ∀ m ∈ N, k * m * k⁻¹ ∈ N) (hkK : ∀ m ∈ K, k * m * k⁻¹ ∈ K)
    (hfix : ∀ m ∈ N, k * m * k⁻¹ = m → m = 1) {x : G} (hx : x ∈ N)
    (hxK : k * x * k⁻¹ * x⁻¹ ∈ K) : x ∈ K := by
  let f : K → K := fun m => ⟨k * m * k⁻¹ * (m : G)⁻¹, K.mul_mem (hkK _ m.2) (K.inv_mem m.2)⟩
  have hinj : Function.Injective f := by
    intro m m' h
    have h' : k * (m : G) * k⁻¹ * (m : G)⁻¹ = k * (m' : G) * k⁻¹ * (m' : G)⁻¹ :=
      congrArg Subtype.val h
    exact Subtype.ext (eq_of_comm_eq hN hkN hfix (hKN m.2) (hKN m'.2) h')
  obtain ⟨m, hm⟩ := Finite.injective_iff_surjective.1 hinj ⟨k * x * k⁻¹ * x⁻¹, hxK⟩
  have hm' : k * (m : G) * k⁻¹ * (m : G)⁻¹ = k * x * k⁻¹ * x⁻¹ := congrArg Subtype.val hm
  have := eq_of_comm_eq hN hkN hfix (hKN m.2) hx hm'
  rw [← this]
  exact m.2

end CFSG.CGT.T75Q
