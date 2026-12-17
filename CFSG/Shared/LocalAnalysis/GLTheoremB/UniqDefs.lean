module

public import CFSG.LocalAnalysis.ComponentInitial.LinearFlagElation
public import CFSG.LocalAnalysis.GLTheoremB.UniqDefs
import CFSG.LocalAnalysis.ComponentInitial.LinearCoverModel

namespace CFSG.HardMathSupport.Solomon.UniquenessMaximal
open CFSG.Open
open CFSG.LocalAnalysis.GLTheoremB

public theorem exists_equiv_projectiveSL {X : Type} [Group X] (h : IsLThreeFour X) :
    ∃ (F : Type) (_ : Field F) (_ : Finite F), Nat.card F = 4 ∧
      Nonempty (X ≃* CFSG.LocalAnalysis.ComponentInitial.LinearFlag.projectiveSL 3 F) := by
  obtain ⟨F, _, _, hcard, ⟨e⟩⟩ := h
  exact ⟨F, inferInstance, inferInstance, hcard,
    ⟨(e.trans (CFSG.Assembly.LowTwoRank.projectiveSpecialLinearGroupEquivStatedProj 3 F).symm).trans
      (CFSG.LocalAnalysis.ComponentInitial.LinearCover.projectiveSpecialLinearEquivProjectiveSL
        3 F)⟩⟩

end CFSG.HardMathSupport.Solomon.UniquenessMaximal
