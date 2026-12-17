module

public import CFSG.LocalAnalysis.OddStandard.ONanSylowStageA
public import Certificates.Certificate6141
public import Certificates.Certificate6142
public import Certificates.Data.ONanF2Quot

public section

namespace CFSG.OddStandard.ONanRec

open CFSG.CosetTable CFSG.Blueprint F2

theorem alpBound_cert : Finite AlpGrp ∧ Nat.card AlpGrp ≤ 512 :=
  Certificates.certificate6141

theorem stageA5_ON_cert :
    StageA5 NativeSporadic.ON :=
  stageA5_ON alpBound_cert

end CFSG.OddStandard.ONanRec
