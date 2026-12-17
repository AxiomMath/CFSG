module

public import CFSG.Blueprint.Chevalley
import CFSG.LieType.Chevalley.AdjointCenter
import CFSG.LieType.Steinberg.G2.Perfect

namespace CFSG.Quasithin.H13
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley
open scoped Matrix
variable {K : Type} [Field K] [Finite K]

public theorem isSimpleGroup_adjointGroup_G2
    (hK : 3 ≤ Nat.card K) :
    IsSimpleGroup (adjointGroup .G2 K) := by
  have h := (CFSG.LieType.Steinberg.Adjoint.isQuasisimple_g2_of_three_le_card K hK).2.1
  exact ((QuotientGroup.quotientMulEquivOfEq
    (CFSG.LieType.Chevalley.center_adjointGroup_eq_bot (τ := .G2) (K := K))).trans
      QuotientGroup.quotientBot).symm.isSimpleGroup

end CFSG.Quasithin.H13
