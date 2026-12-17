module

public import CFSG.HardMathSupport.Dickson.LocalTwoBalance.Cross.T1
public import CFSG.HardMathSupport.Dickson.LocalTwoBalance.Cross.W2.TriD4ThreeSixAux.TwoPoly
public import CFSG.HardMathSupport.Dickson.LocalTwoBalance.Cross.W2.TriD4ThreeSixAux.Six
public import CFSG.HardMathSupport.Timmesfeld.LangTorus.CentralizerTrivialOuterT
public import CFSG.HardMathSupport.Timmesfeld.LangTorus.CentralizerTrivialOuterQ3
public import CFSG.HardMathSupport.Timmesfeld.LangTorus.OuterFieldAny
import CFSG.Mathlib.GroupTheory.Subgroup.Center

public section

namespace CFSG.HardMathSupport.Dickson.LocalTwoBalance.Cross

open CFSG.Open CFSG.HardMathSupport.Solomon.LocalBalance CFSG.Blueprint CFSG.Blueprint.Chevalley
  CFSG.LieType.Chevalley CFSG.HardMathSupport.Timmesfeld.CrossChar
  CFSG.HardMathSupport.Timmesfeld.LocalTwo CFSG.HardMathSupport.Timmesfeld.LangTorus

set_option linter.unusedSectionVars false


theorem innerPlaneBalanceAt_trialityD4_three : InnerPlaneBalanceAt .trialityD4 3 :=
  fun q hv p hp hp7 _ hpq he =>
    innerPlaneBalanceAtP_trialityD4_3 d4TwoPoly_holds frobeniusOnRoots_proved t1_pieces
      (fun q hv => center_eq_bot_of_conj_injective (conj_injective_cat_trialityD4 q hv))
      q hv p hp hp7 hp7 hpq he

theorem innerPlaneBalanceAt_trialityD4_six : InnerPlaneBalanceAt .trialityD4 6 :=
  fun q hv p hp hp7 _ hpq he =>
    innerPlaneBalanceAtP_trialityD4_6 (anyKindCommute_of_T anyKindCommuteT_holds)
      anyKindNoFrobenius_of_outer anyKindCommuteThreeFull_holds frobeniusOnRoots_proved t1_pieces
      (fun q hv => center_eq_bot_of_conj_injective (conj_injective_cat_trialityD4 q hv))
      q hv p hp hp7 hp7 hpq he

end CFSG.HardMathSupport.Dickson.LocalTwoBalance.Cross
