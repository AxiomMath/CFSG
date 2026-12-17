module

public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.SixteenDefs
public import CFSG.Quasithin.Background.P3OrthoOm4
import CFSG.Mathlib.GroupTheory.Commutator.Basic
import CFSG.Mathlib.GroupTheory.IsPerfect
import CFSG.Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

public section

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo

open CFSG.Open CFSG.Open.StatedAPI CFSG.Quasithin.G11.P3Ortho Subgroup
open scoped MatrixGroups

private theorem omegaPlus_equiv {Y : Type} [Group Y] (h : IsOmegaPlus Y 4 2) :
    ∃ (K : Type) (_ : Field K) (_ : Finite K) (_ : CharP K 2), 4 ≤ Nat.card K ∧
      Nonempty (Y ≃* (SL(2, K) × SL(2, K))) := by
  obtain ⟨-, K, _, _, hcard, ⟨e⟩⟩ := h
  have : Fintype K := Fintype.ofFinite K
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : CharP K 2 :=
    charP_of_card_eq_prime_pow (p := 2) (f := 2) (by rw [← Nat.card_eq_fintype_card, hcard])
  have h4 : 4 ≤ Nat.card K := by rw [hcard]; norm_num
  obtain ⟨ε⟩ := Om4.iso_of_card K h4
  have hZ : Subgroup.center ↥(StatedOmega (StatedQuadPlus 2 K)) = ⊥ :=
    center_bot_of_mulEquiv ε (by rw [Subgroup.center_prod, center_SL2_eq_bot', Subgroup.bot_prod_bot])
  have hS : (StatedScalars (Fin 2 ⊕ Fin 2) K).subgroupOf (StatedOmega (StatedQuadPlus 2 K)) = ⊥ :=
    le_bot_iff.1 (hZ ▸ statedScalars_subgroupOf_le_center _)
  let q : StatedProj (StatedOmega (StatedQuadPlus 2 K)) ≃* ↥(StatedOmega (StatedQuadPlus 2 K)) :=
    (QuotientGroup.quotientMulEquivOfEq hS).trans QuotientGroup.quotientBot
  exact ⟨K, inferInstance, inferInstance, inferInstance, h4, ⟨(e.trans q).trans ε⟩⟩

theorem s16c1610_center_of_isOmegaPlus_four_two {Y : Type} [Group Y]
    (h : IsOmegaPlus Y 4 2) : Subgroup.center Y = ⊥ := by
  obtain ⟨K, _, _, _, -, ⟨e⟩⟩ := omegaPlus_equiv h
  exact center_bot_of_mulEquiv e (by rw [Subgroup.center_prod, center_SL2_eq_bot', Subgroup.bot_prod_bot])

theorem s16c1610_commutator_of_isOmegaPlus_four_two {Y : Type} [Group Y]
    (h : IsOmegaPlus Y 4 2) : _root_.commutator Y = ⊤ := by
  obtain ⟨K, _, _, _, h4, ⟨e⟩⟩ := omegaPlus_equiv h
  have hSL := CFSG.ClassicalModels.specialLinear_isPerfect_two_of_four_le_card K h4
  exact commutator_eq_top_of_equiv e (s16c167_frame_isPerfect_prod hSL hSL).commutator_eq_top

end CFSG.LocalAnalysis.UniquenessCase.PartTwo
