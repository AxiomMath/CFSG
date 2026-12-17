module

public import Certificates.Certificate7031
import Certificates.Kernel.J27031.Final

public section

namespace CFSG.Quasithin.H13.LocDbl

open CFSG.QuasithinUnique.K1.SporadicPerm CFSG.Sporadic.J2
open CFSG.Blueprint.NativeSporadic (Carrier)

theorem oddIndexBound_J2 :
    OddIndexBound CFSG.Blueprint.NativeSporadic.J2 [1152, 1920] := by
  have h := KD.J27031.oddIndexBound
  exact OddIndexBound.of_mulEquiv (A := ↥J) (A' := CFSG.Blueprint.NativeSporadic.J2)
    nativeEquiv.symm h

end CFSG.Quasithin.H13.LocDbl
