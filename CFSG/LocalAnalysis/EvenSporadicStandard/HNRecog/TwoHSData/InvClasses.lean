
module

public import CFSG.LocalAnalysis.EvenSporadicStandard.HNRecog.TwoHSData.InvClassesBase

public import CFSG.LocalAnalysis.EvenSporadicStandard.HNRecog.TwoHSData.Basic
public import CFSG.LocalAnalysis.EvenSporadicStandard.HNRecog.TwoHSData.CheckSpec
public import CFSG.LocalAnalysis.EvenSporadicStandard.HNRecog.TwoHSData.Elems
public import CFSG.LocalAnalysis.EvenSporadicStandard.HNRecog.TwoHSData.InvCheck
public import CFSG.LocalAnalysis.EvenSporadicStandard.HNRecog.TwoHSData.SylowCover
public import CFSG.LocalAnalysis.EvenSporadicStandard.HNRecog.TwoHSData.WClassSpec
public import Certificates.Certificate26771

public section

namespace CFSG.EvenSporadicStandard.HNRecog

open Subgroup CFSG.Sporadic.Th CFSG.Sporadic.Th.Native CFSG.Sporadic.Schreier
  CFSG.Sporadic.Schreier.Native CFSG.Sporadic.SmallOddCore CFSG.Sporadic.SmallOddCore.Native

section Cert

local notation "𝒞" => CFSG.Sporadic.SmallOddCore.conjClass

theorem invClasses_classSpec (hP : Nat.card ↥P1408 = 177408000) :
    ClassSpec classz elemZ ∧ ClassSpec classaz (elemA * elemZ) ∧
      ClassSpec classb elemB ∧ ClassSpec classz₁ elemZ₁ :=
  have h := Certificates.certificate26771 hP
  ⟨h.z, h.az, h.b, h.z₁⟩

end Cert

end CFSG.EvenSporadicStandard.HNRecog
