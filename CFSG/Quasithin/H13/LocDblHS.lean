module

import all CFSG.Blueprint.NativeSporadic
import CFSG.Quasithin.H13.LocDblHSLat
public import CFSG.LocalAnalysis.QuasithinUnique.Ch1.A312ListMain
public import CFSG.LocalAnalysis.QuasithinUnique.K1.SporadicHS
public meta import CFSG.LocalAnalysis.QuasithinUnique.K1.SporadicHS
public import Certificates.Certificate7029
public meta import Certificates.Data.CFSGNative.H13.LocDblDc

public section

namespace CFSG.Quasithin.H13.LocDbl

open CFSG.QuasithinUnique.K1.SporadicPerm CFSG.Sporadic.SmallF2
open CFSG.Blueprint.NativeSporadic (Carrier)
open CFSG.Sporadic.HS.Native (hsData)

theorem sylowNoDouble_HS :
    SylowNoDouble (Carrier .HS) := by
  have hF : Facts hsData 3 := CFSG.Sporadic.HS.hsFacts
  have h : SylowNoDouble CFSG.Blueprint.NativeSporadic.HS :=
    SylowNoDouble.of_mulEquiv (A := ↥(J hsData)) (A' := CFSG.Blueprint.NativeSporadic.HS)
      (seedEquiv hF.toBaseFacts).symm sylowNoDouble_HS_lat
  exact h

end CFSG.Quasithin.H13.LocDbl
