module

public import CFSG.LocalAnalysis.StandardType.GGSporKRestClosure
public import CFSG.Sporadic.Bridge.LySurj
import Certificates.Kernel.LyThree.Facts

public section

namespace CFSG.StandardType.SporadicShape

theorem sporKRest_cover_Ly_3 :
    SporKRestCover 3 (TauCeti.CFSGIndex.sporadic .Ly).Group := by
  obtain ⟨e⟩ := CFSG.Sporadic.Bridge.Ly.nonempty_mulEquiv
  exact @SporKRestCover.of_mulEquiv Blueprint.NativeSporadic.Ly
    (TauCeti.CFSGIndex.sporadic .Ly).Group inferInstance inferInstance e 3
    CertificateChecks.KernelLyThree.cover_native

end CFSG.StandardType.SporadicShape
