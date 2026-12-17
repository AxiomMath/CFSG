module

public import CFSG.LocalAnalysis.AGLEmbedding.OneSmallDefs
import CFSG.LocalAnalysis.AGLEmbedding.KFactProofs.L34Local

namespace CFSG.AGLEmbedding

public theorem card_of_isLinThreeFour {K : Type} [Group K] (h : IsLinThreeFour K) :
    Nat.card K = 20160 := by
  obtain ⟨ε⟩ := KFactProofs.L34Local.nonempty_equiv_of_isLinThreeFour h
  rw [Nat.card_congr ε.toEquiv]
  have hk : Nat.card (GaloisField 2 2) = 4 := by
    rw [GaloisField.card 2 2 (by norm_num)]
    norm_num
  exact CFSG.RankThree.PartTwo.KFacts.L34.card_projectiveSL hk

end CFSG.AGLEmbedding
