module

public import CFSG.HardMathSupport.Lang.E6Descent.RankTwistedE6
public import CFSG.LocalAnalysis.StandardType.GGTableBExcE6ThreeAd

namespace CFSG.StandardType.NoOffTwE6Three
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley
open CFSG.HardMathSupport.Lang.E6Descent
open CFSG.StandardType.TableBExc.E6Three

public theorem zetaVec_mem_cubeRootTuples {Ω : Type} [Field Ω] {ζ : Ωˣ} (hζ : ζ ^ 3 = 1)
    (v : Fin Tag.E6.rank → ZMod 3) : zetaVec ζ hζ v ∈ cubeRootTuples Ω := by
  rw [mem_cubeRootTuples]
  intro i
  rw [zetaVec_apply, ← pow_mul, mul_comm, pow_mul, hζ, one_pow]

end CFSG.StandardType.NoOffTwE6Three
