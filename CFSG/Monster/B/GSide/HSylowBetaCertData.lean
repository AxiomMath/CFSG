module

public import CFSG.Monster.B.CTIB.HInnerCensus
public import CFSG.Monster.B.CTIB.Rank2158Witness
public meta import CFSG.Monster.B.CTIB.HInnerCert
public import CFSG.Monster.B.GSide.HSylowBetaCertDataInputs
public import Certificates.Certificate3137

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.Monster.B.GSide

open CFSG.Monster.B.CTIB
open CFSG.Monster.B.CTIB.Native (qmul gArr autApply liftImgs6)

theorem hc5_rank_codes :
    hc5Orbit.all (fun z => decide (z < 2 ^ 23) && (z == 0 ||
    (qmul gArr z z == 0 && innerTyRank (innerTy innerTab z) == 2048 &&
      innerTyRank (innerTy innerTab (qmul gArr (2 ^ 22) z)) == 2048 &&
      innerTyRank (innerTy innerTab (qmul gArr 4456968 z)) == 2168 &&
      innerTyRank (innerTy innerTab (qmul gArr 4456968 (qmul gArr (2 ^ 22) z))) == 2168))) =
    true :=
  Certificates.certificate3137.2.2.1

end CFSG.Monster.B.GSide
