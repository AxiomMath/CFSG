module

public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.PCore.Defs
public import Mathlib.GroupTheory.IsSubnormal
import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.PCore.PPrimeCore

namespace CFSG.LocalAnalysis.UniquenessCase.UCK.N588A
open Subgroup
variable {G : Type} [Group G] [Finite G] {p : ℕ}

public theorem _root_.CFSG.LocalAnalysis.RankThreeTheoremC.comp618_map_pPrimeCore_le [Fact p.Prime] {H : Subgroup G}
    (hH : H.IsSubnormal) : (CFSG.pPrimeCore p H).map H.subtype ≤ CFSG.pPrimeCore p G := by
  induction hH with
  | top => exact (CFSG.pPrimeCore_map_iso p (Subgroup.topEquiv (G := G))).le
  | step H K hle hK hN ih => exact (RankThree.PartTwo.Sec21.FF84.map_pPrimeCore_le_of_normal' hle hN).trans ih

end CFSG.LocalAnalysis.UniquenessCase.UCK.N588A

namespace CFSG.HardMathSupport.Timmesfeld.CrossChar
open scoped Classical
variable {K : Type} [Field K]

public theorem two_eq_zero_of_card (hK : Nat.card K = 2) : (2 : K) = 0 := by
  have := charP_two_of_card_two' hK
  exact CharP.cast_eq_zero K 2

end CFSG.HardMathSupport.Timmesfeld.CrossChar
