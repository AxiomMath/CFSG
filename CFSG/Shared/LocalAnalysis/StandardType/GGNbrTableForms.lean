module

public import CFSG.LocalAnalysis.StandardType.GGNbrTableForms
import CFSG.Assembly.GL83StatedBridge
import CFSG.Assembly.OrderReductions.LinearOrders

namespace CFSG.StandardType.KD2Pieces1615
open CFSG
open CFSG.Assembly
open CFSG.StandardType

public lemma ltrke2_card_of_label_A13 {X : Type} [Group X]
    (h : GGHasLabel (⟨.A, 1, 3⟩ : LargeEvenLabel) X) : Nat.card X = 504 := by
  unfold GGHasLabel at h
  simp only [LargeEvenRawDatum, LargeEvenRecipeLinear] at h
  obtain ⟨K, hKf, hKfin, hKcard, ⟨e0⟩⟩ := h
  let : Field K := hKf
  let : Finite K := hKfin
  rw [Nat.card_congr e0.toEquiv]
  have hStated : Nat.card (LargeEvenProj (LargeEvenSLGroup (Fin 2) K)) =
      Nat.card (Matrix.ProjectiveSpecialLinearGroup (Fin 2) K) := by
    rw [largeEvenProj_eq_statedProj, largeEvenSLGroup_eq_statedSL]
    exact Nat.card_congr
      (CFSG.Assembly.LowTwoRank.projectiveSpecialLinearGroupEquivStatedProj 2 K).symm.toEquiv
  rw [hStated, CFSG.OrderReductions.LinearOrders.card_projectiveSpecialLinear K 2 (by norm_num),
    hKcard]
  norm_num

end CFSG.StandardType.KD2Pieces1615
