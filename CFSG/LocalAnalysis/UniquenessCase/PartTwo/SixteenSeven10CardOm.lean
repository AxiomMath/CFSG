module

public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.SixteenDefs
public import CFSG.Quasithin.Background.P3OrthoOm4
import CFSG.Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

public section

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo

open CFSG.Open CFSG.Open.StatedAPI CFSG.Quasithin.G11.P3Ortho Subgroup
open scoped MatrixGroups

private theorem cardOm_equiv {Y : Type} [Group Y] (h : IsOmegaPlus Y 4 2) :
    ∃ (K : Type) (_ : Field K) (_ : Finite K), Nat.card K = 4 ∧
      Nonempty (Y ≃* (SL(2, K) × SL(2, K))) := by
  obtain ⟨-, K, _, _, hcard, ⟨e⟩⟩ := h
  have : Fintype K := Fintype.ofFinite K
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : CharP K 2 :=
    charP_of_card_eq_prime_pow (p := 2) (f := 2) (by rw [← Nat.card_eq_fintype_card, hcard])
  have h4 : 4 ≤ Nat.card K := by rw [hcard]; norm_num
  obtain ⟨ε⟩ := Om4.iso_of_card K h4
  have hZ : Subgroup.center ↥(StatedOmega (StatedQuadPlus 2 K)) = ⊥ :=
    center_bot_of_mulEquiv ε
      (by rw [Subgroup.center_prod, center_SL2_eq_bot', Subgroup.bot_prod_bot])
  have hS : (StatedScalars (Fin 2 ⊕ Fin 2) K).subgroupOf (StatedOmega (StatedQuadPlus 2 K)) = ⊥ :=
    le_bot_iff.1 (hZ ▸ statedScalars_subgroupOf_le_center _)
  let q : StatedProj (StatedOmega (StatedQuadPlus 2 K)) ≃* ↥(StatedOmega (StatedQuadPlus 2 K)) :=
    (QuotientGroup.quotientMulEquivOfEq hS).trans QuotientGroup.quotientBot
  exact ⟨K, inferInstance, inferInstance, by rw [hcard]; norm_num, ⟨(e.trans q).trans ε⟩⟩

theorem s16c1610_card_of_isOmegaPlus_four_two {Y : Type} [Group Y] (h : IsOmegaPlus Y 4 2) :
    Nat.card Y = 3600 := by
  obtain ⟨K, _, _, hK, ⟨e⟩⟩ := cardOm_equiv h
  have h60 : Nat.card (SL(2, K)) = 60 := by
    rw [← card_statedSL 2 K, card_statedSL_two, hK]
    norm_num
  rw [Nat.card_congr e.toEquiv, Nat.card_prod, h60]

end CFSG.LocalAnalysis.UniquenessCase.PartTwo
