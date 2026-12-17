module

public import CFSG.Open.LocalVocabulary
public import CFSG.ThirdParty.QiuzhenCFSG.BenderSuzuki.PFchapter1section1.Basic
import CFSG.CharacterTheory.TwoRankLowerBound.Helpers
import CFSG.Mathlib.Algebra.Group.Basic

namespace CFSG.ComponentClassification.AschbacherTheorem5.FusionTwo
open CFSG.Open
open CFSG.BenderSuzuki
open CFSG.BenderSuzuki.PFchapter1section1

public theorem two_le_twoRank_of_four {X : Type*} [Group X] [Finite X] (h : TwoRankAtLeastTwo X) :
    2 ≤ twoRank X := by
  obtain ⟨E, hcard, hsq⟩ := h
  have hE : IsElemAbelian 2 E := by
    refine ⟨isMulCommutative_of_forall_sq_one hsq, ?_⟩
    intro e he
    exact congrArg Subtype.val (hsq ⟨e, he⟩)
  exact CFSG.TwoRankLowerBound.Helpers.le_twoRank_of_elementary X E hE 2 (by
    rw [hcard]
    norm_num)

end CFSG.ComponentClassification.AschbacherTheorem5.FusionTwo
