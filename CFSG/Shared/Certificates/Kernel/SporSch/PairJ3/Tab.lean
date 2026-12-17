module

public import Certificates.Kernel.SporSch.PairJ3.Chain
import CFSG.Certificates.Kernel.SporSch.PairKSound
import Certificates.Kernel.SporSch.PairJ3.Tab

namespace CertificateChecks.KernelSporSch.PJ3Cert
open CFSG.KS
open CFSG.KS.Raw
open CFSG.KS.SporSch
open CFSG.Sporadic.Schreier
open CFSG.Monster.B.Co2
open CFSG.Monster.B.Co2.Native
open CertificateChecks.KernelSporSch
set_option maxRecDepth 400000

public theorem arr_eq (j : Nat) (hj : j < 5) : j3StrongArrs[j]! = unpack 6156 13 (PJ3.S j) := by
  have h := hexTabK_sound PJ3Check.tab j hj
  rewrite [← PJ3Text.eq] at h
  rewrite [j3StrongArrs, getElem!_pos _ j (by simpa using hj), Array.getElem_ofFn]
  exact h

end CertificateChecks.KernelSporSch.PJ3Cert
