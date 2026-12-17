module

public import CFSG.GH74.Uniqueness.SU.SU7Stmts
import CFSG.GH74.Uniqueness.SU.SU7Gen3

namespace CFSG.GH74.Uniqueness.SU.SU7.RF
open Subgroup
open CFSG.GH74.Uniqueness.SU.SU4
variable {G : Type} [Group G] [Finite G] {S : Sylow 2 G} {U : Subgroup G} {M : Subgroup G} {V : Subgroup G} {x : G} {z : G} {A : Subgroup G} {B : Subgroup G} {R : Subgroup G}

public theorem exists_u₀ (hc : Ctx19 S U M V x z A B R) : ∃ u ∈ U, u ≠ 1 ∧ u ≠ z := by
  have hU4 : Nat.card U = 4 := by rw [hc.hyp.four.2.2]; norm_num
  obtain ⟨t₁, ht₁, ht₁1, t₂, ht₂, ht₂1, ht₂₁⟩ := Gen.exists_two_ne_one_of_card_four hU4
  by_cases h : t₁ = z
  · exact ⟨t₂, ht₂, ht₂1, by rw [h] at ht₂₁; exact ht₂₁⟩
  · exact ⟨t₁, ht₁, ht₁1, h⟩

end CFSG.GH74.Uniqueness.SU.SU7.RF
