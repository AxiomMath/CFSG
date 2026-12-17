module

public import CFSG.LocalAnalysis.AGLEmbedding.CaseThreeA15Defs
import CFSG.LocalAnalysis.AGLEmbedding.PhaseThreeBlockRank

namespace CFSG.AGLEmbedding
open CFSG.Open
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G] {P : Sylow 5 G} {M : Subgroup G} {H : Subgroup G} {R : Subgroup G} {c : Fin 3 → G} {σ : G} {τ : G}

public theorem D1A15Data.pRank_three_le (h : D1A15Data P M H R c σ τ) :
    Open.pRank 3 (H ⊓ M) ≤ 3 := by
  by_contra hlt
  exact h.surv.ph3.false_of_four_le_pRank' h.ind Nat.prime_three (by decide) (by norm_num)
    (by omega)

end CFSG.AGLEmbedding
