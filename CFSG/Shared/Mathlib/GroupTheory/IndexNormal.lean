module

public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.Tactic.NormNum.Eq

namespace CFSG.Wreathed.BrauerWong
open scoped commutatorElement
universe u
variable {G : Type u} [Group G] [Finite G]

omit [Finite G] in
public theorem commutator_le_of_index_two {N : Subgroup G} (hN : N.index = 2) :
    commutator G ≤ N := by
  let : N.Normal := Subgroup.normal_of_index_eq_two hN
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hcard : Nat.card (G ⧸ N) = 2 := by rw [← Subgroup.index_eq_card]; exact hN
  let : IsCyclic (G ⧸ N) := isCyclic_of_prime_card hcard
  exact Subgroup.Normal.quotient_commutative_iff_commutator_le.mp IsCyclic.isMulCommutative

end CFSG.Wreathed.BrauerWong

namespace CFSG
open Subgroup
variable {G : Type*} [Group G] [Finite G]

omit [Finite G] in
public theorem index_ne_two_of_isSimpleGroup [IsSimpleGroup G] (hnonab : ∃ a b : G, a * b ≠ b * a)
    (N : Subgroup G) : N.index ≠ 2 := by
  intro hN
  have : N.Normal := Subgroup.normal_of_index_eq_two hN
  rcases this.eq_bot_or_eq_top with h | h
  · subst h
    rw [Subgroup.index_bot] at hN
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hcyc : IsCyclic G := isCyclic_of_prime_card hN
    obtain ⟨a, b, hab⟩ := hnonab
    exact hab (IsCyclic.isMulCommutative.is_comm.comm a b)
  · subst h
    rw [Subgroup.index_top] at hN
    exact absurd hN (by norm_num)

end CFSG
