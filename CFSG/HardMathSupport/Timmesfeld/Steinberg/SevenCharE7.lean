module

public import CFSG.HardMathSupport.Timmesfeld.Steinberg.PrimeCharGroup
import CFSG.HardMathSupport.Timmesfeld.CrossChar.TwCompStabilizer

public noncomputable section

namespace CFSG.HardMathSupport.Timmesfeld.Steinberg

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley

theorem rootCharStabilizerSubgroup_eq_kernelReflectionGroup_E7_seven
    {K : Type} [Field K] (a : Fin Tag.E7.rank → Kˣ) (h : ∀ i, a i ^ 7 = 1) :
    rootCharStabilizerSubgroup a = kernelReflectionGroup a :=
  rootCharStabilizerSubgroup_eq_kernelReflectionGroup_of_pChar (by norm_num)
    (fun χ => (CrossChar.charStabilizer_eq_kernelWeylGroup_E7_seven_affine χ).le) a h

end CFSG.HardMathSupport.Timmesfeld.Steinberg
