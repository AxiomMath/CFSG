module

public import Mathlib.GroupTheory.PGroup
public import Mathlib.Data.Rat.Floor

public section

namespace CFSG.GH74.GLS.Stage2.Signalizer.Ivk8.Syl

open Subgroup

theorem exists_central_involution {Y : Type*} [Group Y] {R : Subgroup Y} [Finite R]
    (hR : IsPGroup 2 ↥R) (hR1 : R ≠ ⊥) :
    ∃ τ ∈ R, orderOf τ = 2 ∧ ∀ g ∈ R, g * τ = τ * g := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Nontrivial ↥R := (Subgroup.nontrivial_iff_ne_bot R).2 hR1
  have : Nontrivial ↥(center ↥R) := hR.center_nontrivial
  have hZp : IsPGroup 2 ↥(center ↥R) := hR.to_subgroup _
  have hZcard : 2 ∣ Nat.card ↥(center ↥R) := by
    rcases hZp.card_eq_or_dvd with h | h
    · have := Finite.one_lt_card (α := ↥(center ↥R))
      omega
    · exact h
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' 2 hZcard
  refine ⟨((z : ↥(center ↥R)) : Y), (z : ↥R).2, ?_, ?_⟩
  · rw [Subgroup.orderOf_coe, Subgroup.orderOf_coe]
    exact hz
  · intro g hg
    have := Subgroup.mem_center_iff.1 z.2 ⟨g, hg⟩
    exact congrArg Subtype.val this

end CFSG.GH74.GLS.Stage2.Signalizer.Ivk8.Syl
