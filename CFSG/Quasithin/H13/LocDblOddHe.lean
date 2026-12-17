module

public import Certificates.Certificate7030
import Certificates.Kernel.He7030.Final

public section

namespace CFSG.Quasithin.H13.LocDbl

open CFSG.QuasithinUnique.K1.SporadicPerm CFSG.Sporadic.He
open CFSG.Blueprint.NativeSporadic (Carrier)

theorem oddIndexBound_He :
    OddIndexBound CFSG.Blueprint.NativeSporadic.He [138240, 138240, 21504] := by
  have h := KD.He7030.oddIndexBound_He_groupK
  exact OddIndexBound.of_mulEquiv (A := ↥J) (A' := CFSG.Blueprint.NativeSporadic.He)
    heEquivJ.symm h

end CFSG.Quasithin.H13.LocDbl
