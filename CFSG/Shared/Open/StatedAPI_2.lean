module

public import CFSG.Open.StatedDefs
import CFSG.LocalAnalysis.ComponentInitial.LinearFlagOrder
import CFSG.Open.StatedAPI

namespace CFSG.Open.StatedAPI

public theorem card_statedSL_eq_prod {K : Type} [Field K] [Finite K] {d : ℕ} (hd : 1 ≤ d) :
    Nat.card (StatedSL d K) =
      Nat.card K ^ (d * (d - 1) / 2) * ∏ j ∈ Finset.Icc 2 d, (Nat.card K ^ j - 1) := by
  rw [card_statedSL]
  exact LocalAnalysis.ComponentInitial.LinearFlag.card_SL_eq hd

end CFSG.Open.StatedAPI
