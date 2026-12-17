module

public import CFSG.LocalAnalysis.QuasithinUnique.K1.SporadicRu
import all CFSG.LocalAnalysis.QuasithinUnique.K1.SporadicRu
public import CFSG.LocalAnalysis.QuasithinUnique.Constrained.A5.Kc3SporPermK1
public import CFSG.LocalAnalysis.QuasithinUnique.Constrained.A5.Kc3SporLineMain
public import CFSG.Blueprint.NativeSporadic
import all CFSG.Blueprint.NativeSporadic
public import Certificates.Certificate4120
import Certificates.Kernel.LocalQT.Base.C4143
import Certificates.Kernel.LocalQT.Base.C4143H

public section

namespace CFSG.QuasithinUnique.A5.Kc3SporRu

open CFSG.QuasithinUnique.K1.SporadicPerm CFSG.Sporadic.SmallF2 CFSG.Blueprint.NativeSporadic
  CFSG.QuasithinUnique.A5.Kc3SporLine CFSG.QuasithinUnique.A5.Kc3SporPerm
open CFSG.Sporadic.Ru.Native (ruData)

instance
    : Finite (J ruData) := Nat.finite_of_card_ne_zero (by rw [Ch1.SporLat.RuK.ru_card]; norm_num)

theorem ru_cert' :
    BaseCertS ruData.n ruB
    (slpTabsA (tab ruData.n (a ruData)).toArray (tab ruData.n (b ruData)).toArray ruProg) ruQp
    154 187 191 189 193 ruEnum.1 ruEnum.2.1 ruEnum.2.2 14 := by
  rw [ru_ta, ru_tb]
  have : slpTabsA ruTa ruTb ruProg = ruSLP := by simp [ruSLP]
  rw [this]
  exact KD.LQT.C4143.cert

theorem ru_data :
    genTabs ruData.n ruSg = ruQp.map (fun p =>
      (slpTabsA (tab ruData.n (a ruData)).toArray (tab ruData.n (b ruData)).toArray
        ruProg)[p.1]!) ∧
    genTabsInv ruData.n ruSg = ruQp.map (fun p =>
      (slpTabsA (tab ruData.n (a ruData)).toArray (tab ruData.n (b ruData)).toArray
        ruProg)[p.2]!) ∧
    BaseEnumOK ruData.n ruB (genTabs ruData.n ruSg) (genTabsInv ruData.n ruSg) ruEnum.1
      ruEnum.2.1 ruEnum.2.2 ∧ Nat.card ruR = 2 ^ 14 :=
  baseCertS_data (Γ := J ruData) (n := ruData.n) ruB (base_lt CFSG.Sporadic.Ru.ruFacts)
    (base_property CFSG.Sporadic.Ru.ruFacts) (a ruData) (b ruData) ruProg KD.LQT.C4143.valid ruQp 154 187 191 189 193
    ruEnum.1 ruEnum.2.1 ruEnum.2.2 14 ru_cert'

theorem ru_R_card :
    Nat.card ruR = 2 ^ 14 := ru_data.2.2.2

theorem ruR_isPGroup :
    IsPGroup 2 ruR := IsPGroup.of_card ru_R_card

theorem ruR_index :
    ¬ 2 ∣ ruR.index := by
  have h1 := Subgroup.card_mul_index ruR
  rw [ru_R_card, Ch1.SporLat.RuK.ru_card] at h1
  have h2 : ruR.index = 8906625 := by omega
  rw [h2]
  norm_num

theorem ru_hall
    : ∀ E : Subgroup (J ruData), E ≤ ruR → (∀ x ∈ E, ∀ y ∈ E, x * y = y * x) →
    (∀ x ∈ E, x * x = 1) → Nat.card E = 16 → ¬ PairFibersAllowed (Fin ruPD.n) E :=
  Certificates.certificate4120 ru_ta ru_tb (base_property CFSG.Sporadic.Ru.ruFacts)

theorem kc3LocalFor_ru :
    Kc3LocalFor (Kc3Spor .Ru) := by
  have hno := noDelta5Norm_of_sylow (Fin ruPD.n) ruR_isPGroup ruR_index ru_hall
  refine kc3LocalFor_of_noDelta5Norm (Γ := J ruData) ?_ hno
  intro X _ ⟨e⟩
  exact ⟨e.trans (seedEquiv CFSG.Sporadic.Ru.ruFacts.toBaseFacts)⟩

theorem kc3For_ru :
    Kc3For (Kc3Spor .Ru) :=
  kc3For_of_localFor (isoInv_spor .Ru) kc3LocalFor_ru

end CFSG.QuasithinUnique.A5.Kc3SporRu
