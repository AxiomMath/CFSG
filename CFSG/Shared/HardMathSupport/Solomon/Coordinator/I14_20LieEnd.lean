module

public import CFSG.HardMathSupport.Solomon.Coordinator.I14_20LieEnd
public import CFSG.LocalAnalysis.GLTheoremA.S8.Lemma84Inputs
import CFSG.HardMathSupport.Solomon.Coordinator.GFR2FamSpor
import CFSG.LocalAnalysis.GLTheoremA.PartI.AltDownComp

namespace CFSG.LocalAnalysis.GLTheoremA.S8.L84.ClsRed
open CFSG.Open
open CFSG.Yardstones.Md0ec50421ce4
open CFSG.LocalAnalysis.GLTheoremA
open CFSG.HardMathSupport.Solomon.Coordinator (fixSubgroup LieOrderBridge sporOrd SporadicOrdersTable)

public theorem card_sp48 (hB : LieOrderBridge) {T : Type} [Group T] [Finite T] (h : catalogIs T isSp48) :
    Nat.card T = 1056706560 := by
  obtain ⟨i, hi, ⟨f⟩⟩ := h
  cases i with
  | lie d =>
    obtain ⟨d, hv⟩ := d
    cases d with
    | B n q =>
      rcases n with _ | _ | _ | n
      · exact False.elim hi
      · exact False.elim hi
      · have hq : q.card = 8 := hi
        rw [hB ⟨_, hv⟩ T ⟨f⟩]
        show orderBC 2 q.card = 1056706560
        rw [hq]
        decide
      · exact False.elim hi
    | _ => exact False.elim hi
  | _ => exact False.elim hi

end CFSG.LocalAnalysis.GLTheoremA.S8.L84.ClsRed
