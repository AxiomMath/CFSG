module

public import CFSG.Open.StatedDefs
import CFSG.LieType.Universal.Symplectic
import CFSG.Mathlib.Algebra.Field.ZMod
import CFSG.Open.StatedAPI

namespace CFSG.HardMathSupport.Dickson.LocalTwoBalance.Cross.W2
open CFSG.Open
variable {K : Type} [Field K] [Finite K]

public theorem center_statedSp_eq_bot (hK : Nat.card K = 2) (n : ℕ) :
    Subgroup.center (StatedSp n K) = ⊥ := by
  have : CharP K 2 := charP_two_of_card_two hK
  rw [CFSG.LieType.Universal.Symplectic.center_eq,
    CFSG.Open.StatedAPI.statedScalars_subgroupOf_statedSp_eq_bot]

end CFSG.HardMathSupport.Dickson.LocalTwoBalance.Cross.W2
