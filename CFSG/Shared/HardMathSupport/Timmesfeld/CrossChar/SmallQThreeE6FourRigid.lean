module

public import CFSG.HardMathSupport.Timmesfeld.CrossChar.E6ThreeScLift
public import CFSG.HardMathSupport.Timmesfeld.CrossChar.SmallQThreeE6FourRigid

namespace CFSG.HardMathSupport.Timmesfeld.CrossChar.SmallQ3
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Steinberg.Minuscule
open CFSG.LieType.Steinberg
open CFSG.LieType.Steinberg.Minuscule.MinData (toWeight reflectWeight)
open scoped commutatorElement
set_option linter.unusedSectionVars false

public theorem foldr_e6StarS_w0 {k : Type} [Field k] (v : Fin Tag.E6.rank → kˣ) :
    e6W0FourWord.foldr e6StarS v = fun l => (v (e6RhoFour l))⁻¹ := by
  funext l
  have h1 : e6WtEval (e6W0FourWord.foldr e6StarS v) (Pi.single l 1) =
      e6W0FourWord.foldr e6StarS v l := by
    simp [e6WtEval, Pi.single_apply]
  rw [← h1, e6WtEval_foldr, e6W0FourWord_foldl_reflectWeight]
  simp [e6WtEval, Pi.single_apply, zpow_neg]

end CFSG.HardMathSupport.Timmesfeld.CrossChar.SmallQ3

namespace CFSG.LieType.SeitzGeneration.ExcHighThree
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Chevalley
open CFSG.LieType.Steinberg.Minuscule
open CFSG.LieType.Steinberg.CentralExt.MinusculeClosed
open CFSG.LieType.Steinberg
open CFSG.HardMathSupport.Timmesfeld.CrossChar
open CFSG.HardMathSupport.Timmesfeld.CrossChar.SmallQ3
set_option linter.unusedSectionVars false

public theorem twl_sigma_minTorus {k : Type} [Field k] (θ : k →+* k) (u : Fin Tag.E6.rank → kˣ) :
    TwistedE6.sigma k θ (minTorus e6Data_valid k u) =
      minTorus e6Data_valid k (fun l => Units.map θ.toMonoidHom (u (e6RhoFour l))) := by
  induction u using CFSG.LieType.Chevalley.ExceptionalCover.torusVec_induction with
  | h1 =>
    have e : (fun l => Units.map θ.toMonoidHom ((1 : Fin Tag.E6.rank → kˣ) (e6RhoFour l))) = 1 := by
      funext l
      simp
    rw [map_one, map_one, e, map_one]
  | hmul t t' ht ht' =>
    have e : (fun l => Units.map θ.toMonoidHom ((t * t') (e6RhoFour l))) =
        (fun l => Units.map θ.toMonoidHom (t (e6RhoFour l))) *
          fun l => Units.map θ.toMonoidHom (t' (e6RhoFour l)) := by
      funext l
      simp
    rw [map_mul, map_mul, ht, ht', e, map_mul]
  | hsingle a s =>
    have e : (fun l => Units.map θ.toMonoidHom
        ((Pi.mulSingle a s : Fin Tag.E6.rank → kˣ) (e6RhoFour l))) =
        Pi.mulSingle (e6RhoFour a) (Units.map θ.toMonoidHom s) := by
      funext l
      by_cases hl : l = e6RhoFour a
      · subst hl
        simp [e6RhoFour_apply_apply]
      · have : e6RhoFour l ≠ a := fun h => hl (by rw [← h, e6RhoFour_apply_apply])
        simp [Pi.mulSingle_eq_of_ne hl, Pi.mulSingle_eq_of_ne this]
    rw [e, minTorus_mulSingle, minTorus_mulSingle, TwistedE6.sigma_hm]
    rfl

end CFSG.LieType.SeitzGeneration.ExcHighThree
