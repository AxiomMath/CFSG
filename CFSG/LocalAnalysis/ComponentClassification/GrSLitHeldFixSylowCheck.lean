
module


public import CFSG.LocalAnalysis.ComponentClassification.GrSLitHeldFixSylowData
public import CFSG.Sporadic.HeldB.InnerCheck
public import CFSG.Sporadic.HeldB.OuterArithCheck
public import CFSG.Sporadic.SmallOddCore.ClassSimple
public import CFSG.Sporadic.SuzOddCore.RestrictDefs
public meta import CFSG.LocalAnalysis.ComponentClassification.GrSLitHeldFixSylowData
public meta import CFSG.Sporadic.HeldB.InnerCheck
public meta import CFSG.Sporadic.HeldB.OuterArithCheck
public meta import CFSG.Sporadic.SmallOddCore.ClassSimple
public meta import CFSG.Sporadic.SuzOddCore.RestrictDefs
public meta import Certificates.Data.CFSGNative.PSL3Four.Basic
public meta import Certificates.Data.CFSGNative.Schreier.Check
public import CFSG.LocalAnalysis.ComponentClassification.GrSLitHeldFixSylowCheckInputs
public import Certificates.Certificate2329

public section

namespace CFSG.ComponentClassification.GrSLit.HeldFix

open CFSG.PSL3Four.Native CFSG.Sporadic.HeldB CFSG.Sporadic.SmallOddCore CFSG.Sporadic.SuzOddCore
open CFSG.Monster.B.Co2.Native CFSG.Certificates.Native

theorem hfSylow_check :
    (∀ j < 9, (hfC1Tabs[j]!).size = 8330) ∧ heT1Arr.size = 8330 ∧ hfXTab.size = 8330 ∧
      lettersOK 3 hfXWord = true ∧
      (∀ i < 4, ∀ j ∈ hfTauWords.getD i [], j < 9) ∧ (∀ j ∈ hfYWord, j < 10) ∧
      (∀ i < 6, ∀ j ∈ hfEWords.getD i [], j < 5) ∧
      siftA 8330 (rawLevels 8330 heStrongArrs heBase.toArray) heBase.toArray 0 hfYTab = false ∧
      enumOK 8330 hfT0Tabs hfT0Enum = true ∧ hfT0Enum.tabs.size = 2048 ∧
      (∀ j < 6, ∀ x ∈ hfDelta32, (hfT0Tabs[j]!)[x]! ∈ hfDelta32) ∧
      (List.range 8330).countP (fun i => hfEATab[i]! == i) = 346 :=
  Certificates.certificate2329.1

end CFSG.ComponentClassification.GrSLit.HeldFix
