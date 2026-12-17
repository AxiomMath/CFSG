module

public import CFSG.LocalAnalysis.StandardType.GGSporKRestModelLink
public import Certificates.Certificate1023005
public import CFSG.Sporadic.J2.Simple
public import CFSG.Sporadic.Bridge.J2
public import CFSG.Sporadic.Th.F2Spec
import Certificates.Kernel.SporCovBase.J2Glue

public section

namespace CFSG.StandardType.SporadicShape

open CFSG.Sporadic.J2

private theorem ggSporKRestJ2_leaf {p : ℕ} (h : SporKRestCover p ↥J) :
    SporKRestCover p (TauCeti.CFSGIndex.sporadic .J2).Group := by
  let : Mul TauCeti.SporadicName.J2.Group := Monoid.toMul
  let : Group ↥J := J.toGroup
  let : Mul ↥J := Monoid.toMul
  obtain ⟨e⟩ := CFSG.Sporadic.Bridge.J2.nonempty_mulEquiv
  have f : ↥J ≃* TauCeti.SporadicName.J2.Group :=
    (CFSG.Sporadic.J2.nativeEquiv.symm).trans e
  show SporKRestCover p TauCeti.SporadicName.J2.Group
  exact SporKRestCover.of_mulEquiv f h

theorem sporKRest_cover_J2_3 :
    SporKRestCover 3 (TauCeti.CFSGIndex.sporadic .J2).Group :=
  ggSporKRestJ2_leaf KD.SporCovBase.J2.sporKRestCover_three_J

theorem sporKRest_cover_J2_5 :
    SporKRestCover 5 (TauCeti.CFSGIndex.sporadic .J2).Group :=
  ggSporKRestJ2_leaf KD.SporCovBase.J2.sporKRestCover_five_J

end CFSG.StandardType.SporadicShape
