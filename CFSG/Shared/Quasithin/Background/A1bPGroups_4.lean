module

public import CFSG.Quasithin.Background.A1bPGroups
import CFSG.RankThree.Asc83Table.GL23
import CFSG.Sporadic.Schreier.RuElemAut

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Quasithin

public theorem s16c167_card_mulAut_E9 {X : Type} [Group X] (h : IsElemAbelianOfRank 3 2 X) :
    Nat.card (MulAut X) = 48 := by
  obtain ⟨e⟩ := h
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rw [Nat.card_congr (MulAut.congr e).toEquiv,
    Nat.card_congr (CFSG.Sporadic.RuSchreier.ruMulAutEquivGL (p := 3) 2).toEquiv]
  exact CFSG.RankThree.Asc83Table.card_GL23

end CFSG.LocalAnalysis.UniquenessCase.PartTwo
