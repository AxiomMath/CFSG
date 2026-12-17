module

public import CFSG.LocalAnalysis.GL83PartI.I_7_13
import CFSG.LocalAnalysis.GLTheoremA.CatA.H248
import CFSG.RankThree.PartOne.S11d.OutAbstract

namespace CFSG.LocalAnalysis.GLTheoremA.H248

public theorem false_of_pRank_le_one (hI : GL83.I_7_13_1) {p : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) {S : Type} [Group S] [Finite S] (hS : IsSimpleGroup S)
    (hnab : ∃ a b : S, a * b ≠ b * a) (hcat : CFSG.Open.IsCatalogGroup S)
    (hrk : CFSG.Open.pRank p (⊤ : Subgroup S) ≤ 1) {A : Subgroup (MulAut S)}
    (hA : CFSG.Open.IsElemAbelian p A) (h3 : p ^ 3 ≤ Nat.card A) : False := by
  have h3' : 3 ≤ CFSG.Open.pRank p (⊤ : Subgroup (MulAut S)) :=
    three_le_pRank_of_card hp hA h3
  have h2' : CFSG.Open.pRank p (⊤ : Subgroup (MulAut S)) ≤ 2 :=
    (hI p hp hp2 S hS hnab hcat hrk).2
  omega

end CFSG.LocalAnalysis.GLTheoremA.H248
