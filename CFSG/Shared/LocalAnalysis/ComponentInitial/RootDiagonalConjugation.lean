module

public import CFSG.LocalAnalysis.ComponentInitial.RootDiagonalConjugation
import CFSG.Mathlib.Algebra.BigOperators.Group.Finset.Defs

namespace CFSG.LocalAnalysis.RankThreeTheoremC.Generic41Spor.Sylow5Omega
open CFSG.Blueprint.Chevalley
open CFSG.Blueprint
open CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley
open scoped Matrix

public theorem rootChar_zpow_dotProduct {τ : Tag} {K : Type} [Field K] (ζ : Kˣ)
    (x v : Fin τ.rank → ℤ) : rootChar (fun i => ζ ^ x i) v = ζ ^ (x ⬝ᵥ v) := by
  simp only [rootChar, ← zpow_mul, dotProduct]
  exact prodZpowSum ζ Finset.univ _

end CFSG.LocalAnalysis.RankThreeTheoremC.Generic41Spor.Sylow5Omega
