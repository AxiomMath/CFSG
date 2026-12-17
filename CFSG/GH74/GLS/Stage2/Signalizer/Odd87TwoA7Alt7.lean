module

public import CFSG.LocalAnalysis.ComponentClassification.CatLeafProofOddExc
import CFSG.ClassicalInvolution.SmallCases.Hat2A7E5Order
import CFSG.Mathlib.GroupTheory.SpecificGroups.Alternating

public section

namespace CFSG.GH74.GLS.Stage2.Signalizer.Odd87

open CFSG CFSG.Assembly.LowTwoRank CFSG.ComponentClassification.CatLeaf
  CFSG.ComponentClassification.CatLeafProof

theorem not_oddLieCentralQuotient_alt7 (hO : LieOrderFormulasInput) {p : ℕ} (hp2 : p ≠ 2)
    {L : Type} [Group L] (h : OddLieCentralQuotient p L)
    (e : L ⧸ Subgroup.center L ≃* alternatingGroup (Fin 7)) : False := by
  obtain ⟨τ, n, f, hadm, hm⟩ := h
  refine ClassicalInvolution.Hat2A7E5.lieModel_odd_card_ne_A7 hO hp2 hadm hm ?_
  rw [Nat.card_congr e.toEquiv]
  exact card_alt7

end CFSG.GH74.GLS.Stage2.Signalizer.Odd87
