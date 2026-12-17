module

public import Certificates.Certificate7031
import Certificates.Kernel.J27031.Final

public section

namespace CFSG.Quasithin.H13.LocDbl

open CFSG.Sporadic.J2
open CFSG.Blueprint.NativeSporadic (Carrier)

theorem sylowNoDouble_J2 :
    SylowNoDouble (Carrier .J2) := by
  have h : SylowNoDouble CFSG.Blueprint.NativeSporadic.J2 :=
    SylowNoDouble.of_mulEquiv (A := ↥J) (A' := CFSG.Blueprint.NativeSporadic.J2) nativeEquiv.symm
      KD.J27031.sylowNoDouble
  exact h

end CFSG.Quasithin.H13.LocDbl
