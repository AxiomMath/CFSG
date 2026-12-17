module

public import CFSG.LocalAnalysis.AGLEmbeddingD2.McLaughlin.WeakBlockModuleData.ParabolicCover
import CFSG.LocalAnalysis.AGLEmbedding.KFactProofs.JStarElimOrders
import CFSG.TauCeti.GroupTheory.SpecificGroups.CFSG.Index

namespace CFSG.LocalAnalysis.RankThreeTheoremC
open CFSG.AGLEmbedding
open CFSG.AGLEmbeddingD2.McLaughlin
open CFSG.AGLEmbeddingD2.McLaughlin.WeakBlockModuleData

public theorem a6a_card_isLThreeTwo {X : Type} [Group X] (hX : IsLThreeTwo X) : Nat.card X = 168 := by
  obtain ⟨d, ⟨q, hq7, hd⟩, ⟨e⟩⟩ := hX
  obtain ⟨hp, hn⟩ := primePower_card_seven hq7
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have hL : IsLinTwoIndex 7 1 d := ⟨q, hd, hp, hn⟩
  have hcard : Nat.card (TauCeti.CFSGIndex.lie d).Group = 7 ^ 1 * (((7 ^ 1) ^ 2 - 1) / 2) :=
    card_catGroup_linTwo (p := 7) (n := 1) (by norm_num) (by norm_num) hL
  rw [Nat.card_congr e.toEquiv, hcard]
  norm_num

end CFSG.LocalAnalysis.RankThreeTheoremC
