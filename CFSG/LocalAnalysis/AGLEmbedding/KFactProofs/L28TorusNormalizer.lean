module

public import CFSG.LocalAnalysis.AGLEmbedding.CaseTwoDefs
import CFSG.LocalAnalysis.AGLEmbedding.KFactProofs.CaseTwoLocalL28

public section

namespace CFSG.AGLEmbedding

open KFactProofs.L28Local

private theorem l28TorusData {L : Type} [Group L] [Finite L] (hL : IsCaseTwoGroup 3 L)
    (T : Sylow 3 L) : L28Data L (T : Subgroup L) := by
  obtain ⟨ε₀⟩ := nonempty_equiv_G8 hL
  exact l28Data_of_equiv ε₀ T

section Intrinsic

variable {L : Type} [Group L] [Finite L]

end Intrinsic

end CFSG.AGLEmbedding
