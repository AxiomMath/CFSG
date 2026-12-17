module

public import CFSG.LocalAnalysis.GLTheoremA.S9.Defs
import CFSG.HardMathSupport.Solomon.Coordinator.LieOrderBridgeHolds

namespace CFSG.LocalAnalysis.GLTheoremA.K14Spor
open CFSG.Open
open CFSG.Yardstones.Md0ec50421ce4

public theorem card_u5two {S : Type} [Group S] [Finite S] (hcat : catalogIs S S9.isU5two) :
    Nat.card S = 13685760 := by
  obtain ⟨i, hi, ⟨f⟩⟩ := hcat
  cases i with
  | lie d =>
    obtain ⟨d, hv⟩ := d
    cases d with
    | twistedA n q =>
      rcases n with _ | _ | _ | _ | _ | n
      · exact False.elim hi
      · exact False.elim hi
      · exact False.elim hi
      · exact False.elim hi
      · have hq : q.card = 2 := hi
        rw [CFSG.HardMathSupport.Solomon.Coordinator.lieOrderBridge_holds ⟨_, hv⟩ S ⟨f⟩]
        show orderTwistedA 4 q.card = 13685760
        rw [hq]
        decide
      · exact False.elim hi
    | _ => exact False.elim hi
  | _ => exact False.elim hi

end CFSG.LocalAnalysis.GLTheoremA.K14Spor

namespace CFSG.LocalAnalysis.GLTheoremA.K14Spor
open CFSG.Open
open CFSG.Yardstones.Md0ec50421ce4

public theorem card_sp6two {S : Type} [Group S] [Finite S] (hcat : catalogIs S S9.isSp6two) :
    Nat.card S = 1451520 := by
  obtain ⟨i, hi, ⟨f⟩⟩ := hcat
  cases i with
  | lie d =>
    obtain ⟨d, hv⟩ := d
    cases d with
    | B n q =>
      rcases n with _ | _ | _ | _ | n
      · exact False.elim hi
      · exact False.elim hi
      · exact False.elim hi
      · have hq : q.card = 2 := hi
        rw [CFSG.HardMathSupport.Solomon.Coordinator.lieOrderBridge_holds ⟨_, hv⟩ S ⟨f⟩]
        show orderBC 3 q.card = 1451520
        rw [hq]
        decide
      · exact False.elim hi
    | _ => exact False.elim hi
  | _ => exact False.elim hi

end CFSG.LocalAnalysis.GLTheoremA.K14Spor
