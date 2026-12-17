module

public import CFSG.Sporadic.SmallOddCore.HSData
public import CFSG.Sporadic.SmallOddCore.ClassSimple
public meta import CFSG.Sporadic.SmallOddCore.HSData
public meta import CFSG.Sporadic.SmallOddCore.ClassSimple
public meta import Certificates.Data.CFSGNative.PSL3Four.Basic
public import CFSG.Sporadic.SmallOddCore.HSLocalCheckInputs
import Certificates.Kernel.Sporadic.HS.L2273F
public import CFSG.Sporadic.SmallOddCore.HSCosetInputs

public section

namespace CFSG.Sporadic.SmallOddCore

open CFSG.PSL3Four.Native CFSG.Sporadic.SmallOddCore.Native

theorem hs_local_Q :
    enumOK 3850 hsQGens hsQEnum = true ∧ hsQEnum.tabs.size = 64 ∧
      normalOK 3850 hsQEnum.tabs hsC1Tabs hsC1Invs hsQGens = true :=
  KD.HSL.facts2273.2.1

theorem hs_local_C1 :
    enumOK 3850 hsC1Tabs hsC1Enum = true ∧ hsC1Enum.tabs.size = 7680 ∧
      (hsC1Enum.tabs.toList.filter (commAll 3850 hsQGens)).length = 4 :=
  KD.HSL.facts2273.2.2.1

theorem hs_local_D :
    enumOK 3850 hsDGens hsDEnum = true ∧ hsDEnum.tabs.size = 360 ∧
      normalOK 3850 hsDEnum.tabs hsC2Tabs hsC2Invs hsDGens = true :=
  KD.HSL.facts2273.2.2.2.1

theorem hs_local_classes :
    hsDOrbits.size = 7 ∧ hsDGens.size = 2 ∧
      (∀ l < 7, orbitOK 3850 hsDGens hsDInvs (wordTabS 3850 hsDGens (hsDClassWords.getD l []))
        hsDOrbits[l]! = true ∧ hsDOrbits[l]!.tabs.size = hsDClassSizes.getD l 0) ∧
      (∀ l < 7, ∀ l' < 7, l ≠ l' →
        notInOK hsDOrbits[l]!.tabs (wordTabS 3850 hsDGens (hsDClassWords.getD l' [])) = true) ∧
      (∀ l < 7, ∀ j ∈ hsDClassWords.getD l [], j < hsDGens.size) ∧
      wordTabS 3850 hsDGens (hsDClassWords.getD 0 []) = idTab 3850 :=
  KD.HSL.facts2273.2.2.2.2.2.1

theorem hs_local_cover : coverAllOK hsDEnum.tabs hsDOrbits = true :=
  KD.HSL.facts2273.2.2.2.2.2.2.1

end CFSG.Sporadic.SmallOddCore
