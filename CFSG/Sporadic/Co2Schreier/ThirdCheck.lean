
module


public import CFSG.Sporadic.Co2Schreier.CoreCheck
public meta import CFSG.Sporadic.Co2Schreier.CoreCheck
public import CFSG.Sporadic.Co2Schreier.ThirdCheckInputs
public import Certificates.Certificate2061
public import Certificates.Certificate2059

public section

namespace CFSG.Sporadic.Co2Schreier

open CFSG.Monster.B.Co2.Native CFSG.Certificates.Native CFSG.Monster.B.Mathieu
  CFSG.Sporadic.Co2Cert CFSG.Sporadic.SmallF2.Native

theorem third_check : thirdCheck (thirdLevels witRec) witRec.third.baseIndices.toArray uArr
    (rawLevels 2300 co2StrongArrs co2BaseArr) co2BaseArr = true :=
  Certificates.certificate2061.1

end CFSG.Sporadic.Co2Schreier
