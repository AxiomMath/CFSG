module

public import CFSG.LocalAnalysis.GLTheoremB.I2810.Defs
import CFSG.LocalAnalysis.GLTheoremB.I2810.Step0Off
import CFSG.LocalAnalysis.GLTheoremB.I2810.Step0Cent
import CFSG.LocalAnalysis.GLTheoremB.I2810.Step0Concl
import CFSG.LocalAnalysis.GLTheoremB.I2810.Step0Quasi
import CFSG.LocalAnalysis.GLTheoremB.I2810.Step0Offender

public section

open CFSG.Open CFSG.LocalAnalysis.GLTheoremB CFSG.LocalAnalysis.GLTheoremB.Prop95Iv
open scoped commutatorElement

namespace CFSG.LocalAnalysis.GLTheoremB.Prop95Iv.I2810

section Step0
variable {X : Type} [Group X] [Finite X] {W K S : Subgroup X} [W.Normal]

theorem s0_off (h : Setup28 W K S) (_hq : IsQuasisimple ↥(bar W K))
    (_hnt : ¬ K ≤ Subgroup.centralizer (vOf W K S : Set X)) {A : Subgroup X}
    (hA : Quasithin.IsMaxElemAbelian S A) :
    (Subgroup.centralizer (A : Set X)).relIndex (vOf W K S) ≤ (kerAct W K S).relIndex A :=
  s0_off_aux h hA

end Step0

end CFSG.LocalAnalysis.GLTheoremB.Prop95Iv.I2810
