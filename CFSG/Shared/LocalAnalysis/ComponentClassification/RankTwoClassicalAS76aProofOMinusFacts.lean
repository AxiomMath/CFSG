module

public import CFSG.RankThree.PartTwo.NotationBlocks
import CFSG.LocalAnalysis.ComponentClassification.RankTwoClassicalAS76aProofOMinusFacts
import CFSG.Mathlib.Algebra.Field.ZMod

namespace CFSG.CGT.Foote82.BranchB
open CFSG.Open
open CFSG.RankThree.PartTwo
open Matrix

public theorem isQuasisimple_omegaMinusTwo_two : CFSG.Open.IsQuasisimple ↥(omegaMinusTwo 2) := by
  obtain ⟨hs, hc, hna⟩ :=
    CFSG.ComponentClassification.RankTwoClassical.isSimpleGroup_statedOmega_quadMinus_small
      (K := ZMod 2) (n := 2 + 1) (Or.inr rfl)
      omHirrZ
  have hs' : IsSimpleGroup ↥(omegaMinusTwo 2) := hs
  have hc' : commutator ↥(omegaMinusTwo 2) = ⊤ := hc
  have hna' : ¬ ∀ x y : ↥(omegaMinusTwo 2), x * y = y * x := hna
  refine ⟨hc', ?_⟩
  have hZ : Subgroup.center ↥(omegaMinusTwo 2) = ⊥ := by
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center ↥(omegaMinusTwo 2)) with
      h0 | h0
    · exact h0
    · exact absurd (fun x y => Subgroup.mem_center_iff.1 (h0 ▸ Subgroup.mem_top y) x) hna'
  have e : ↥(omegaMinusTwo 2) ⧸ Subgroup.center ↥(omegaMinusTwo 2) ≃* ↥(omegaMinusTwo 2) :=
    (QuotientGroup.quotientMulEquivOfEq hZ).trans QuotientGroup.quotientBot
  exact e.isSimpleGroup

end CFSG.CGT.Foote82.BranchB
