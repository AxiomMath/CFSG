module

public import CFSG.LocalAnalysis.ComponentClassification.RankTwoSporadicHNTests
public import Certificates.Data.Kernel.LocalQT.Nats
import CFSG.Certificates.Kernel.LocalQTNatsXSound

namespace CertificateChecks.KernelSpor.HNAS
open CFSG.KC.LQT.NP
open CFSG.ComponentClassification.RankTwoSporadic.HN
set_option maxRecDepth 400000

public theorem parse_eq {s : String} {cs : List Char} {L : List Nat} (hs : s = String.ofList cs)
    (h : natsOK cs L = true) : parseNatsHN s = L.toArray := by
  unfold parseNatsHN
  rw [hs]
  exact congrArg List.toArray (natsX_sound cs L h)

end CertificateChecks.KernelSpor.HNAS
