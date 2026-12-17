
module


public import CFSG.Quasithin.Recognition.RuRank3TitsSyl
public meta import CFSG.Quasithin.Recognition.RuRank3TitsSyl
public meta import CFSG.Sporadic.Schreier.RuOrbit
public meta import CFSG.Sporadic.Schreier.RuCheckChains
public meta import Certificates.Data.CFSGNative.MonsterB.Co2Chain
public import CFSG.Quasithin.Recognition.RuRank3RuGraphDataInputs
import Certificates.Kernel.SporSch.Ru.Glue7046
public import CFSG.Quasithin.Recognition.RuRank3Tits13
public meta import CFSG.Quasithin.Recognition.RuRank3Tits13

public section

namespace CFSG.Quasithin.RuRank3

open CFSG.Sporadic.Schreier.Tits CFSG.Sporadic.RuSchreier
open CFSG.Monster.B.Co2 CFSG.Monster.B.Co2.Native CFSG.Certificates CFSG.Certificates.Native

theorem ruStabs_check :
    (allLt 2 fun i => isInvA 4060 (ruFGArr i) (invCand 4060 (ruFGArr i)) &&
      ruSift 4060 (ruField4060 3) ruJoinBase (ruFGArr i) && (ruFGArr i)[0]! == 0 &&
      (ruFGArr i)[1]! == 1) = true ∧
    (allLt 2 fun i => isInvA 4060 (ruEGArr i) (invCand 4060 (ruEGArr i)) &&
      ruSift 4060 (ruField4060 3) ruJoinBase (ruEGArr i) && (ruEGArr i)[0]! == 0 &&
      (ruEGArr i)[ruG0]! == ruG0) = true ∧
    orbCheck 4060 ruFGArrs = true ∧ (allLt 4060 fun x => decide (ruFLab[x]! < 8)) = true ∧
    orbCheck 4060 ruEGArrs = true ∧ (allLt 4060 fun x => decide (ruELab[x]! < 9)) = true :=
  CertificateChecks.KernelSporSch.Glue7046.c7046.2.1

theorem ruRF_check :
    (∀ b : Fin 8 → Bool, selCount 4060 ruFLab b = 1755 → bAt b ruFLab[0]! = true →
      bAt b ruFLab[1]! = false →
      (allLt 4060 fun x => bAt b ruFLab[x]! == ruRowA ruTI1 x) = true ∨
      (allLt 4060 fun x => !(bAt b ruFLab[x]!) || !(ruInS x)) = true) ∧
    (∀ b : Fin 9 → Bool, selCount 4060 ruELab b = 1755 → bAt b ruELab[0]! = false →
      bAt b ruELab[ruG0]! = false →
      (allLt 4060 fun x => bAt b ruELab[x]! == ruRowA ruTIG0 x) = true ∨
      (allLt 4060 fun x => bAt b ruELab[x]! == (ruQLab[x]! == ruQLab[1]!)) = true) :=
  CertificateChecks.KernelSporSch.Glue7046.c7046.2.2.2

end CFSG.Quasithin.RuRank3
