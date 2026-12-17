
module


public import CFSG.Quasithin.Recognition.RuRank3RuGraphData
public import CFSG.Quasithin.Recognition.RuRank3TitsCls
public import CFSG.Sporadic.Schreier.TitsGraphCheck
public meta import CFSG.Quasithin.Recognition.RuRank3RuGraphData
public meta import CFSG.Quasithin.Recognition.RuRank3TitsCls
public meta import CFSG.Quasithin.Recognition.RuRank3TitsSyl
public meta import CFSG.Sporadic.Schreier.TitsGraphCheck
public meta import CFSG.Sporadic.Schreier.RuOrbit
public meta import Certificates.Data.CFSGNative.MonsterB.Co2Chain
public import CFSG.Quasithin.Recognition.RuRank3RuAutDataInputs
import Certificates.Kernel.SporSch.Ru.Glue7045

public section

namespace CFSG.Quasithin.RuRank3

open CFSG.Sporadic.Schreier.Tits CFSG.Sporadic.RuSchreier
open CFSG.Monster.B.Co2 CFSG.Monster.B.Co2.Native CFSG.Certificates CFSG.Certificates.Native

theorem ruCount_check : (allLt 1755 fun j => ruCountOK j) = true :=
  CertificateChecks.KernelSporSch.Glue7045.c7045.1

end CFSG.Quasithin.RuRank3
