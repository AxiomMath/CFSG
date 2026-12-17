module

public import CFSG.LocalAnalysis.StandardType.GGSporKRestClosure
public import CFSG.Sporadic.Bridge.LySurj
import Certificates.Kernel.LyFivePc.Facts
public import CFSG.RankThree.Native.LyFiveSpec
public import CFSG.Sporadic.Schreier.LyCheckSep

public section

namespace CFSG.StandardType.SporadicShape

theorem sporKRest_cover_Ly_5 :
    SporKRestCover 5 (TauCeti.CFSGIndex.sporadic .Ly).Group := by
  obtain ⟨e⟩ := CFSG.Sporadic.Bridge.Ly.nonempty_mulEquiv
  exact @SporKRestCover.of_mulEquiv Blueprint.NativeSporadic.Ly
    (TauCeti.CFSGIndex.sporadic .Ly).Group inferInstance inferInstance e 5
    CertificateChecks.KernelLyFivePc.cover_native

end CFSG.StandardType.SporadicShape
