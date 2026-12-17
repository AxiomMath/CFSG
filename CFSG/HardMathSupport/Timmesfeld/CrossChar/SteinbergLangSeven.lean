module

public import CFSG.HardMathSupport.Timmesfeld.CrossChar.SteinbergLangE78
public import CFSG.HardMathSupport.Timmesfeld.CrossChar.PlanesToralSevenProved
public import CFSG.HardMathSupport.Timmesfeld.LocalTwo.ExcInnerTorus
public import CFSG.HardMathSupport.Timmesfeld.LocalTwo.CrossLin
import CFSG.Mathlib.GroupTheory.OrderOfElement
import CFSG.Shared.HardMathSupport.Timmesfeld.CrossChar.BadThreeLang

public section

namespace CFSG.HardMathSupport.Timmesfeld.CrossChar

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.HardMathSupport.Timmesfeld.LangTorus
  CFSG.LieType.AlgebraicGroups CFSG.HardMathSupport.Timmesfeld.LocalTwo
  CFSG.HardMathSupport.Solomon.LocalBalance CFSG.LieType.SeitzGeneration CFSG.TauCetiBridge

set_option linter.unusedSectionVars false


section Balance

variable (hsub : LangSubnormal) (hin : LangComponentsQuasisimple .inner)
  (hsu : LangComponentsQuasisimple .suN) (htw : LangComponentsQuasisimple .twoD)
  (hex : LangComponentsQuasisimple .exc)

include hsub hin hsu htw hex

theorem steinbergLang_langTorusPlaneBalance_E7_seven_split
    (w : WeylGroup Tag.E7) : LangTorusPlaneBalance Tag.E7 w 7 fun q => 7 ∣ q - 1 :=
  steinbergLang_langTorusPlaneBalance_E78 (Or.inl rfl) Nat.prime_seven
    (fun _ _ b hb => (Steinberg.rootCharStabilizerSubgroup_eq_kernelReflectionGroup_E7_seven b
      hb).le) e7Neg_smul (fun q hq2 hQ => ⟨by omega, by omega⟩) hsub hin hsu htw hex w

theorem steinbergLang_langTorusPlaneBalance_E8_seven_split
    (w : WeylGroup Tag.E8) : LangTorusPlaneBalance Tag.E8 w 7 fun q => 7 ∣ q - 1 :=
  steinbergLang_langTorusPlaneBalance_E78 (Or.inr rfl) Nat.prime_seven
    (fun _ _ b hb => (Steinberg.rootCharStabilizerSubgroup_eq_kernelReflectionGroup_E8_seven b
      hb).le) e8Neg_smul (fun q hq2 hQ => ⟨by omega, by omega⟩) hsub hin hsu htw hex w

end Balance

section Frontier

variable (hsub : LangSubnormal)
  (hin : LangComponentsQuasisimple .inner)
  (hsu : LangComponentsQuasisimple .suN) (htw : LangComponentsQuasisimple .twoD)
  (hex : LangComponentsQuasisimple .exc)

include hsub hin hsu htw hex

theorem steinbergLang_innerPlaneBalanceAtP_E7_one_seven
    (htor : LangToralPlane Tag.E7 7) : InnerPlaneBalanceAtP .E7 1 fun p => p = 7 := by
  intro q hv p hp hp7 hR hpq he
  subst hR
  obtain ⟨K, _, _, hK, -, ⟨e⟩⟩ := exists_catEquiv_adjointGroup Even.chevalleyBridgesAll.e7 q hv
  have h1 : 7 ∣ Nat.card K - 1 := by
    rw [hK]
    exact dvd_sub_one_of_orderOf_eq_one' (hK ▸ Nat.card_pos) he
  have hpK : ¬ 7 ∣ Nat.card K := by
    have : 1 ≤ Nat.card K := Nat.card_pos
    omega
  exact InnerPlaneBalance.of_mulEquiv e (steinbergLang_innerPlaneBalance_of_toralPlane
    Nat.prime_seven htor (steinbergLang_langTorusPlaneBalance_E7_seven_split hsub hin hsu htw hex)
    K hpK h1)

theorem steinbergLang_innerPlaneBalanceAtP_E8_one_seven
    (htor : LangToralPlane Tag.E8 7) : InnerPlaneBalanceAtP .E8 1 fun p => p = 7 := by
  intro q hv p hp hp7 hR hpq he
  subst hR
  obtain ⟨K, _, _, hK, -, ⟨e⟩⟩ := exists_catEquiv_adjointGroup Even.chevalleyBridgesAll.e8 q hv
  have h1 : 7 ∣ Nat.card K - 1 := by
    rw [hK]
    exact dvd_sub_one_of_orderOf_eq_one' (hK ▸ Nat.card_pos) he
  have hpK : ¬ 7 ∣ Nat.card K := by
    have : 1 ≤ Nat.card K := Nat.card_pos
    omega
  exact InnerPlaneBalance.of_mulEquiv e (steinbergLang_innerPlaneBalance_of_toralPlane
    Nat.prime_seven htor (steinbergLang_langTorusPlaneBalance_E8_seven_split hsub hin hsu htw hex)
    K hpK h1)

theorem steinbergLang_hE7c1 :
    InnerPlaneBalanceAtP .E7 1 fun p => p = 7 :=
  steinbergLang_innerPlaneBalanceAtP_E7_one_seven hsub hin hsu htw hex
    (Torality.langToralPlane_of_bar Nat.prime_seven planesToralBar_E7_seven)

theorem steinbergLang_hE8c1 :
    InnerPlaneBalanceAtP .E8 1 fun p => p = 7 :=
  steinbergLang_innerPlaneBalanceAtP_E8_one_seven hsub hin hsu htw hex
    (Torality.langToralPlane_of_bar Nat.prime_seven planesToralBar_E8_seven)

end Frontier

end CFSG.HardMathSupport.Timmesfeld.CrossChar
