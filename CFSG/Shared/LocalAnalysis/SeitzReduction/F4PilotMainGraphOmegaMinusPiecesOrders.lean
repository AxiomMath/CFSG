module

public import CFSG.Open.StatedDefs
import CFSG.LocalAnalysis.SeitzReduction.F4PilotMainGraphOmegaMinusPiecesOrders

namespace CFSG.LocalAnalysis.UniquenessCase.UC22.KOrdNat
open CFSG.Open
variable {K : Type} [Field K] [Finite K] [CharP K 2] {b : K} {c : K}

public theorem card_statedOmega_quadMinus_two_eq (hirr : ∀ s : K, s ^ 2 + b * s + c ≠ 0) :
    Nat.card ↥(StatedOmega (StatedQuadMinus 2 K b c)) = Nat.card K ^ 2 * (Nat.card K ^ 4 - 1) := by
  rw [CFSG.SeitzReduction.F4Pilot.natCard_statedOmega_quadMinus_two hirr,
    CFSG.SeitzReduction.F4Pilot.ordSL_two, ← pow_mul, show 2 * 2 = 4 from rfl]

end CFSG.LocalAnalysis.UniquenessCase.UC22.KOrdNat
