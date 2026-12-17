module

public import CFSG.LocalAnalysis.StandardType.GGSporKRestClosure
public import CFSG.Sporadic.Co3
public import CFSG.Sporadic.Bridge.Co3Surj
import Certificates.Kernel.SporCovF2.Co3Glue

public section

namespace CFSG.StandardType.SporadicShape

open CFSG.Sporadic.SmallF2
open CFSG.Sporadic.Co3.Native (co3Data)

theorem sporKRest_cover_Co3_5_carrier :
    SporKRestCover 5 Blueprint.NativeSporadic.Co3 :=
  @SporKRestCover.of_mulEquiv ↥(J co3Data) Blueprint.NativeSporadic.Co3 inferInstance inferInstance
    CFSG.Sporadic.Bridge.Co3.nativeEquiv.symm 5 KD.SporCovF2.Co3.sporKRestCover_five_J

theorem sporKRest_cover_Co3_5 :
    SporKRestCover 5 (TauCeti.CFSGIndex.sporadic .Co3).Group := by
  obtain ⟨e⟩ := CFSG.Sporadic.Bridge.Co3.nonempty_mulEquiv
  exact @SporKRestCover.of_mulEquiv Blueprint.NativeSporadic.Co3
    (TauCeti.CFSGIndex.sporadic .Co3).Group inferInstance inferInstance e 5
    sporKRest_cover_Co3_5_carrier

end CFSG.StandardType.SporadicShape
