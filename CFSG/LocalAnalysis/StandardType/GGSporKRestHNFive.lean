module

public import CFSG.LocalAnalysis.StandardType.GGSporKRestClosure
public import CFSG.Sporadic.Bridge.HNSurj
import Certificates.Kernel.HN1023016.Facts

public section

namespace CFSG.StandardType.SporadicShape

theorem sporKRest_cover_HN_5 :
    SporKRestCover 5 (TauCeti.CFSGIndex.sporadic .HN).Group := by
  obtain ⟨e⟩ := CFSG.Sporadic.Bridge.HN.nonempty_mulEquiv
  exact @SporKRestCover.of_mulEquiv Blueprint.NativeSporadic.HN
    (TauCeti.CFSGIndex.sporadic .HN).Group inferInstance inferInstance e 5
    CertificateChecks.KernelHN1023016.sporKRest_cover_HN_5_native

end CFSG.StandardType.SporadicShape
