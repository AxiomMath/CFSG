module

public import CFSG.HardMathSupport.Solomon.Coordinator.I14_20LieEnd
public import CFSG.Yardstones.Md0ec50421ce4.Definitions
import CFSG.LocalAnalysis.GLTheoremA.CatA.I1416QSporThreeSmall
import CFSG.LocalAnalysis.GLTheoremA.CatA.I1416SporOrderDvd604800

namespace CFSG.RankThree.PartTwo.Sec15.Sylow155R3
open CFSG
open CFSG.RankThree.PartTwo
open CFSG.HardMathSupport.Solomon.Coordinator
open scoped commutatorElement

public theorem k9_not_isChevSimple_J2 (hb : LieOrderBridge) {T : Type} [Group T]
    (e : T ≃* Blueprint.NativeSporadic.J2) (q : ℕ) :
    ¬ CFSG.Yardstones.Md0ec50421ce4.IsChevSimple q T := by
  have hc : Nat.card T = 604800 :=
    (Nat.card_congr e.toEquiv).trans KFacts.KS14.card_nativeJ2
  have : Finite T := Nat.finite_of_card_ne_zero (by rw [hc]; norm_num)
  exact LocalAnalysis.GLTheoremA.I1416QRows.not_isChevSimple_of_not_lieOrder hb hc
    (fun d hd =>
      LocalAnalysis.GLTheoremA.I1416Rows.OrderDvd604800.lieOrderFormula_ne_604800 hd)
    (by decide) (by decide) (by decide) q

end CFSG.RankThree.PartTwo.Sec15.Sylow155R3
