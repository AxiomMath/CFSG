module

public import CFSG.LocalAnalysis.EvenSporadicStandard.Fin76b.AutEModel
public import CFSG.LocalAnalysis.EvenSporadicStandard.Fin76b.BetaJ2
import Certificates.Kernel.Fin76bOm.Bridge

public section

namespace CFSG.EvenSporadicStandard.Fin76b.J2

open Subgroup CFSG.Sporadic.Th CFSG.Sporadic.Th.Native CFSG.Sporadic.Schreier
open CFSG.Sporadic.SmallOddCore CFSG.Sporadic.SmallOddCore.Native

theorem autEClass_j2P :
    AutEClass ↥j2P := by
  obtain ⟨ht0, h0⟩ := CertificateChecks.KernelC24608.j2_autEFact_t0
  exact AutEClass.of_class _ h0 (fun t ht2 hs => exists_conj_t0 ht0 t ht2 hs)

end CFSG.EvenSporadicStandard.Fin76b.J2
