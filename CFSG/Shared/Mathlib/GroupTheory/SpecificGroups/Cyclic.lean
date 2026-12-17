module

public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.NoncommCoprod
import Mathlib.GroupTheory.SpecificGroups.Cyclic

namespace CFSG.LocalAnalysis.UniquenessCase.UC22
open Subgroup
variable {G : Type*} [Group G]

public theorem eq_of_orderOf_two_of_isCyclic [Finite G] {D : Subgroup G} (hD : IsCyclic ↥D)
    {a b : G} (ha : a ∈ D) (hb : b ∈ D) (ha2 : orderOf a = 2) (hb2 : orderOf b = 2) :
    a = b := by
  have he : zpowers (⟨a, ha⟩ : ↥D) = zpowers ⟨b, hb⟩ := by
    rw [IsCyclic.subgroup_eq_iff_card_eq, Nat.card_zpowers, Nat.card_zpowers,
      Subgroup.orderOf_mk, Subgroup.orderOf_mk, ha2, hb2]
  have hmem : (⟨b, hb⟩ : ↥D) ∈ zpowers (⟨a, ha⟩ : ↥D) := he ▸ mem_zpowers _
  obtain ⟨n, hn⟩ := mem_zpowers_iff.1 hmem
  have hn' : a ^ n = b := by simpa using congrArg Subtype.val hn
  rw [← zpow_mod_orderOf, ha2] at hn'
  rcases Int.emod_two_eq_zero_or_one n with h | h
  · rw [Nat.cast_ofNat, h, zpow_zero] at hn'
    rw [← hn', orderOf_one] at hb2
    exact absurd hb2 (by norm_num)
  · rw [Nat.cast_ofNat, h, zpow_one] at hn'
    exact hn'

end CFSG.LocalAnalysis.UniquenessCase.UC22

namespace CFSG
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G] {T : Subgroup G}

omit [Finite G] in
public theorem comm_mem_T {x y : G} (hx : x ∈ T) (hy : y ∈ T) : ⁅x, y⁆ ∈ T :=
  T.mul_mem (T.mul_mem (T.mul_mem hx hy) (T.inv_mem hx)) (T.inv_mem hy)

end CFSG

namespace CFSG
open scoped commutatorElement Pointwise
variable {X : Type} [Group X] [Finite X]

omit [Finite X] in
public theorem commute_of_mem_inf_centralizer {P : Subgroup X} {z y : X}
    (hz : z ∈ P ⊓ Subgroup.centralizer (P : Set X)) (hy : y ∈ P) : y * z = z * y :=
  Subgroup.mem_centralizer_iff.mp hz.2 y hy

end CFSG
