module

public import CFSG.LocalAnalysis.OddStandard.SmallF3.HypA2.ClassS
public import CFSG.GH74.Orders.LieType

public section

namespace CFSG.OddStandard.SmallF3.HypA2

open Subgroup CFSG.Blueprint CFSG.Open

theorem inSB_of_psl_two_three_eight {K : Type} [Group K] (h : LieModel K .PSL 2 3 8) :
    InSB K := by
  have hcard8 : Nat.card K = ordA 1 (3 ^ 8) :=
    GH74.card_of_lieModel_PSL (G := K) (n := 2) (p := 3) (f := 8) (by norm_num) h
  refine ⟨⟨.PSL, 2, 8, h⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcard8]
    decide
  · exact ⟨3, .PSL, 2, by rw [show (2 : ℕ) ^ 3 = 8 by norm_num]; exact h⟩
  · intro e he
    have hcarde : Nat.card K = ordA 1 (3 ^ e) :=
      GH74.card_of_lieModel_PSL (G := K) (n := 2) (p := 3) (f := e) (by norm_num) he
    have heq : 3 ^ e = 3 ^ 8 :=
      ComponentClassification.GSThmB.Catalog7Std.Om8.eq_of_ordA_one_eq_odd (show Odd (3 ^ e) by exact (show Odd 3 by exact ⟨1, by norm_num⟩).pow)
        (show Odd (3 ^ 8) by exact (show Odd 3 by exact ⟨1, by norm_num⟩).pow)
        (hcarde.symm.trans hcard8)
    have he8 : e = 8 := Nat.pow_right_injective (by norm_num : 2 ≤ 3) heq
    exact ⟨3, by rw [he8]; norm_num⟩
  · intro h'
    have hcardD : Nat.card K = ordD 4 (3 ^ 1) :=
      (CFSG.ClassicalInvolution.card_statedClassicalModel_of_ne_two (G := K) (t := .POmegaPlus)
        (n := 4) (p := 3) (f := 1) (by norm_num)
        (LieModel.statedClassicalModel_of_ne_zero (G := K) (t := .POmegaPlus) (n := 4) (p := 3)
          (f := 1) (by norm_num) h')).2.2.2.2.1 rfl
    exact absurd (hcard8.symm.trans hcardD) (by decide)
  · intro h''
    have hcardD : Nat.card K = ordTwistedD 4 (3 ^ 1) :=
      (CFSG.ClassicalInvolution.card_statedClassicalModel_of_ne_two (G := K) (t := .POmegaMinus)
        (n := 4) (p := 3) (f := 1) (by norm_num)
        (LieModel.statedClassicalModel_of_ne_zero (G := K) (t := .POmegaMinus) (n := 4) (p := 3)
          (f := 1) (by norm_num) h'')).2.2.2.2.2 rfl
    exact absurd (hcard8.symm.trans hcardD) (by decide)

end CFSG.OddStandard.SmallF3.HypA2
