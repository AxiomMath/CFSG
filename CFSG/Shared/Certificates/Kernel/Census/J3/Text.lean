module

public import Certificates.Kernel.Census.J3.Text
import CFSG.Certificates.Kernel.Misc.HexFlatSound

namespace CFSG.KD.J3Dc
open CFSG.Sporadic.Schreier
set_option maxRecDepth 100000

public theorem strong_eq {k : Nat} (hk : k < 5) :
    j3StrongArrs[k]! = CFSG.KS.Raw.unpack 6156 13 (CertificateChecks.KernelCensus.J3S.F k) := by
  have h := CFSG.KC.Misc.HexFlat.hexTable_sound CertificateChecks.KernelCensus.J3S.all
  rw [← CertificateChecks.KernelCensus.J3S.eq] at h
  rw [j3StrongArrs, getElem!_pos _ k (by simpa using hk), Array.getElem_ofFn]
  exact h k hk

end CFSG.KD.J3Dc
