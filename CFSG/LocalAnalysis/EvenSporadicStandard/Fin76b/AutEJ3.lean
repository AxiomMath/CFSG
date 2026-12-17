module

public import CFSG.LocalAnalysis.EvenSporadicStandard.Fin76b.AutEModel
public import CFSG.LocalAnalysis.EvenSporadicStandard.Fin76b.BetaJ3
import Certificates.Kernel.Fin76bOm.Bridge

public section

namespace CFSG.EvenSporadicStandard.Fin76b.J3

open Subgroup CFSG.Sporadic.Th CFSG.Sporadic.Th.Native CFSG.Sporadic.Schreier
open CFSG.Sporadic.SmallOddCore CFSG.Sporadic.SmallOddCore.Native

theorem autEClass_j3P :
    AutEClass ↥j3P := by
  obtain ⟨ht0, h0⟩ := CertificateChecks.KernelC24608.j3_autEFact_t0
  exact AutEClass.of_class _ h0 (fun t ht2 _ => exists_conj_t0 ht0 t ht2)

end CFSG.EvenSporadicStandard.Fin76b.J3
