module

public import CFSG.Adapters.StatedSLPerfect
public import CFSG.Blueprint.SourceClassicalTransport
public import CFSG.CGT.PushingUpLit.Transport
public import CFSG.ClassicalInvolution.SmallCases.UpgradeCoverClassical
public import CFSG.HardMathSupport.Solomon.Coordinator.InndiagProxy
public import CFSG.HardMathSupport.Solomon.LocalBalance.Lemma54
public import CFSG.LocalAnalysis.AGLEmbedding.SeitzEqTwo.DescentE
public import CFSG.LocalAnalysis.RankTwoShapes.UnitaryFour.Bridge
public import CFSG.LocalAnalysis.SeitzReduction.EPilotPosition
public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.SixteenDefs
public import CFSG.Models.PGLSimple
public import CFSG.RankThree.PartTwo.KFacts.KS21Mult
public import CFSG.RankThree.PartTwo.Sec4.Census.Item44TwoCoverModels
import CFSG.Shared.LocalAnalysis.UniquenessCase.PartTwo.SixteenDefs_2

public section

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo

open CFSG.Quasithin CFSG.Open Subgroup CFSG.LocalAnalysis.UniquenessCase.UC22

theorem s16h_sl8_center_eq_bot_of_isSLn_two {X : Type} [Group X] [Finite X] {m : ℕ}
    (hm : 2 ≤ m) (h : IsSLn X 2 m) : Subgroup.center X = ⊥ := by
  have : IsSimpleGroup X := s16h_sl8_isSimpleGroup_of_isSLn_two hm h
  have : Group.IsPerfect X := s16h_isPerfect_of_isSLn_two hm h
  rcases Subgroup.Normal.eq_bot_or_eq_top (Subgroup.center X) with hbot | htop
  · exact hbot
  · exfalso
    have hcomm : ∀ a b : X, a * b = b * a := by
      intro a b
      have ha : a ∈ Subgroup.center X := htop ▸ Subgroup.mem_top a
      exact (Subgroup.mem_center_iff.mp ha b).symm
    have : IsMulCommutative X := ⟨⟨hcomm⟩⟩
    exact (Group.IsPerfect.not_isMulCommutative X) inferInstance

theorem s16h_sl8_inf_eq_bot_of_commute {Q : Type*} [Group Q] {A B : Subgroup Q}
    (hcomm : ∀ x ∈ A, ∀ y ∈ B, x * y = y * x) (hB : Subgroup.center ↥B = ⊥) :
    A ⊓ B = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  have hz : (⟨x, hx.2⟩ : ↥B) ∈ Subgroup.center ↥B := by
    rw [Subgroup.mem_center_iff]
    intro y
    exact Subtype.ext (hcomm x hx.1 y y.2).symm
  rw [hB, Subgroup.mem_bot] at hz
  rw [Subgroup.mem_bot]
  simpa using congrArg Subtype.val hz

end CFSG.LocalAnalysis.UniquenessCase.PartTwo
