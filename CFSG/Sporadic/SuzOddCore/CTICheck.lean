module

public import Certificates.Certificate2290

public section

namespace CFSG.Sporadic.SuzOddCore

open CFSG.Monster.B.Co2.Native CFSG.Certificates.Native CFSG.PSL3Four.Native
  CFSG.ComponentClassification.PSL3Four

theorem cti_fix0 : (fixList 0).length = 42 :=
  Certificates.certificate2290.1

theorem cti_fix1 : (fixList 1).length = 54 :=
  Certificates.certificate2290.2.1


theorem card_range_rho0Of (h0 : (fixList 0).length = 42) : Nat.card (rho0Of h0).range = 40320 :=
  (Certificates.certificate2290.2.2 h0 cti_fix1).1.2.1

theorem card_suzDOf (h0 : (fixList 0).length = 42) : Nat.card (suzDOf h0) = 20160 :=
  (Certificates.certificate2290.2.2 h0 cti_fix1).1.2.2.1

end CFSG.Sporadic.SuzOddCore
