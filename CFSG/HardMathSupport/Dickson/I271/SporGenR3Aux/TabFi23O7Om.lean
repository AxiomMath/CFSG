module

public import CFSG.RankThree.PartOne.N143.O7
import CFSG.ClassicalInvolution.Orders.Orthogonal
import CFSG.Mathlib.SetTheory.Cardinal.Finite
import CFSG.Shared.RankThree.PartOne.N143.O7

public section

namespace CFSG.HardMathSupport.Dickson.I271

open CFSG.RankThree.PartOne.N143.O7 (Om modelEquiv)

theorem tabFi23_isSimpleGroup_om : IsSimpleGroup ↥Om := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have := CFSG.ClassicalGroups.Orthogonal.isSimpleGroup_statedProj_statedOmega_quadOdd
    (K := ZMod 3) (n := 3) 3 (by norm_num) le_rfl
  exact (modelEquiv card_zmod_three).symm.isSimpleGroup

theorem tabFi23_nonabelian_om : ∃ a b : ↥Om, a * b ≠ b * a := by
  by_contra hc
  push Not at hc
  have := tabFi23_isSimpleGroup_om
  let : CommGroup ↥Om := { (inferInstance : Group ↥Om) with mul_comm := hc }
  have hp := IsSimpleGroup.prime_card (α := ↥Om)
  rw [AGLEmbedding.KFactProofs.ThreeWeak.O73.card_om] at hp
  norm_num at hp

theorem tabFi23_center_om : Subgroup.center ↥Om = ⊥ := by
  have := tabFi23_isSimpleGroup_om
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center ↥Om) with h | h
  · exact h
  · exfalso
    obtain ⟨a, b, hab⟩ := tabFi23_nonabelian_om
    have ha : a ∈ Subgroup.center ↥Om := by rw [h]; trivial
    exact hab (Subgroup.mem_center_iff.1 ha b).symm

theorem tabFi23_isSimpleGroup_of_equiv_om {T : Type*} [Group T] (e : T ≃* ↥Om) :
    IsSimpleGroup T := by
  have := tabFi23_isSimpleGroup_om
  exact e.isSimpleGroup

theorem tabFi23_nonabelian_of_equiv_om {T : Type*} [Group T] (e : T ≃* ↥Om) :
    ∃ a b : T, a * b ≠ b * a := by
  obtain ⟨a, b, hab⟩ := tabFi23_nonabelian_om
  refine ⟨e.symm a, e.symm b, fun h => hab ?_⟩
  have := congrArg e h
  simpa using this

theorem tabFi23_card_of_equiv_om {T : Type*} [Group T] (e : T ≃* ↥Om) :
    Nat.card T = 4585351680 := by
  rw [Nat.card_congr e.toEquiv, AGLEmbedding.KFactProofs.ThreeWeak.O73.card_om]

end CFSG.HardMathSupport.Dickson.I271
