module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Ring.Aut
public import Mathlib.SetTheory.Cardinal.Finite
import CFSG.LieType.Chevalley.OddTrialityAutomorphismNormalForm

namespace CFSG.HardMathSupport.Dickson.DefCharOuter.TrialityChar3.GraphCorrespondence
open CFSG.LieType.Chevalley
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [Finite K]

public theorem sigma_cube {p f : ℕ} (hK : Nat.card K = (p ^ f) ^ 3) (σ : K ≃+* K)
    (hσ : ∀ c, σ c = c ^ (p ^ f)) : σ ^ 3 = 1 := by
  ext c
  exact ringEquiv_cube_apply_eq hK hσ c

end CFSG.HardMathSupport.Dickson.DefCharOuter.TrialityChar3.GraphCorrespondence
