module

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import CFSG.Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import CFSG.ThirdParty.QiuzhenCFSG.BenderSuzuki.External.Huppert.II.theorem_6_14

namespace CFSG.LocalAnalysis.RankThreeTheoremC.TenThreeThree.ParabComm.Lin

public theorem nonempty_mulEquiv_perm_three_of_card_two {K : Type} [Field K] [Finite K] [CharP K 2]
    (hK : Nat.card K = 2) :
    Nonempty (Matrix.SpecialLinearGroup (Fin 2) K ≃* Equiv.Perm (Fin 3)) := by
  obtain ⟨f⟩ := CFSG.BenderSuzuki.External.huppert_II_6_14_a_psl2_card_two hK
  exact ⟨((QuotientGroup.quotientMulEquivOfEq (center_specialLinear_two_eq_bot K)).trans
    QuotientGroup.quotientBot).symm.trans f⟩

end CFSG.LocalAnalysis.RankThreeTheoremC.TenThreeThree.ParabComm.Lin
