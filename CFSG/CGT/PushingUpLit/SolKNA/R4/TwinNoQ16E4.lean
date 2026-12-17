module

public import CFSG.CGT.PushingUpLit.SolKNA.R4.TwinReduce
public import CFSG.Sporadic.Schreier.Co3Sp6
public import CFSG.LocalAnalysis.EvenSmallLie.OmegaEight.NativeBridge
public import CFSG.Blueprint.SourceClassicalTransport
import Certificates.Kernel.Q16Om8.Glue
import Certificates.Kernel.Q16Sp6.Glue

public section

namespace CFSG.CGT.PushingUpLit.SolKNA.R4

open CFSG.Monster.B.Co2 CFSG.Open CFSG.Sporadic.Schreier.Co3 CFSG.EvenSmallLie.OmegaEight
  CFSG.Blueprint.EvenSource

theorem noQ16E4_holds :
    NoQ16E4 := by
  intro Q _ hQ
  rcases hQ with hQ | hQ
  · obtain ⟨e⟩ := nonempty_mulEquiv_of_statedClassicalModel
      (hQ.statedClassicalModel (by decide)) co3X36_classicalModel
    exact NoQ16.of_injective e.toMonoidHom e.injective CertificateChecks.KernelQ16Sp6.q16Sp6_noQ16
  · obtain ⟨e⟩ := nonempty_mulEquiv_omegaT hQ
    exact NoQ16.of_injective e.toMonoidHom e.injective CertificateChecks.KernelQ16Om8.q16Om8_noQ16

end CFSG.CGT.PushingUpLit.SolKNA.R4
