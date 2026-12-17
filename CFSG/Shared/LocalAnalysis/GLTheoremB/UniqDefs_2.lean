module

public import CFSG.LocalAnalysis.ComponentInitial.LinearFlagElation
public import CFSG.LocalAnalysis.GLTheoremB.UniqDefs
import CFSG.LocalAnalysis.ComponentInitial.LinearCoverModel

namespace CFSG.HardMathSupport.Solomon.Coordinator
open CFSG.Open
open CFSG.LocalAnalysis.GLTheoremB
open CFSG.LocalAnalysis.ComponentInitial.LinearFlag

public theorem exists_equiv_projectiveSL {Y : Type} [Group Y] (h : IsLThreeFour Y) :
    ∃ (k : Type) (_ : Field k), Nat.card k = 4 ∧ Nonempty (Y ≃* projectiveSL 3 k) := by
  obtain ⟨F, hF, _, hcard, ⟨e⟩⟩ := h
  exact ⟨F, hF, hcard, ⟨(e.trans
    (CFSG.Assembly.LowTwoRank.projectiveSpecialLinearGroupEquivStatedProj 3 F).symm).trans
    (CFSG.LocalAnalysis.ComponentInitial.LinearCover.projectiveSpecialLinearEquivProjectiveSL 3 F)⟩⟩

end CFSG.HardMathSupport.Solomon.Coordinator
