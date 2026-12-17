module

public import CFSG.LocalAnalysis.StandardType.GGSporKRestClosure
public import CFSG.Sporadic.Bridge.ThSurj
public import Certificates.Certificate9014
import Certificates.Kernel.ThThreeCov.Facts
public import CFSG.HardMathSupport.Dickson.I271.SporGenR3Aux.TabThCensusInputs
public import CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThSlp
public import CFSG.Perm.CentralizerOrbit
public import CFSG.Sporadic.Ly.ThreeBCount

public section

namespace CFSG.StandardType.SporadicShape.ThThreeCl

open CFSG.Sporadic.Th

end CFSG.StandardType.SporadicShape.ThThreeCl

namespace CFSG.StandardType.SporadicShape

theorem sporKRest_cover_Th_3 :
    SporKRestCover 3 (TauCeti.CFSGIndex.sporadic .Th).Group := by
  obtain ⟨e⟩ := CFSG.Sporadic.Bridge.Th.nonempty_mulEquiv
  exact @SporKRestCover.of_mulEquiv CFSG.Sporadic.Th.J (TauCeti.CFSGIndex.sporadic .Th).Group
    inferInstance inferInstance (CFSG.Sporadic.Th.thEquivJ.symm.trans e) 3 CertificateChecks.KernelThThreeCov.cover1023506

end CFSG.StandardType.SporadicShape
