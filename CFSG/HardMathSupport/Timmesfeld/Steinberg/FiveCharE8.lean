module

public import CFSG.HardMathSupport.Timmesfeld.Steinberg.PrimeCharGroup
import CFSG.HardMathSupport.Timmesfeld.CrossChar.TwCompStabilizer

public noncomputable section

namespace CFSG.HardMathSupport.Timmesfeld.Steinberg

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley

theorem rootCharStabilizerSubgroup_eq_kernelReflectionGroup_E8_five
    {K : Type} [Field K] (a : Fin Tag.E8.rank → Kˣ) (h5 : ∀ i, a i ^ 5 = 1) :
    rootCharStabilizerSubgroup a = kernelReflectionGroup a :=
  rootCharStabilizerSubgroup_eq_kernelReflectionGroup_of_pChar Nat.prime_five
    (fun χ => (CrossChar.charStabilizer_eq_kernelWeylGroup_E8_five_affine χ).le) a h5

end CFSG.HardMathSupport.Timmesfeld.Steinberg
