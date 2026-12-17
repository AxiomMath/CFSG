module

public import CFSG.HardMathSupport.Timmesfeld.Steinberg.PrimeCharGroup
import CFSG.HardMathSupport.Timmesfeld.CrossChar.TwCompStabilizer

public noncomputable section

namespace CFSG.HardMathSupport.Dickson.LocalTwoBalance.Cross.W2

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.HardMathSupport.Timmesfeld.Steinberg

theorem rootCharStabilizerSubgroup_eq_kernelReflectionGroup_E6_five
    {K : Type} [Field K] (a : Fin Tag.E6.rank → Kˣ) (h : ∀ i, a i ^ 5 = 1) :
    rootCharStabilizerSubgroup a = kernelReflectionGroup a :=
  rootCharStabilizerSubgroup_eq_kernelReflectionGroup_of_pChar Nat.prime_five
    (fun χ => (Timmesfeld.CrossChar.charStabilizer_eq_kernelWeylGroup_E6_five_affine χ).le) a h

end CFSG.HardMathSupport.Dickson.LocalTwoBalance.Cross.W2
