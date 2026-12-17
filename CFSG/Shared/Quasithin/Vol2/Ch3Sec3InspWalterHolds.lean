module

public import CFSG.Open.LocalVocabulary
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Classification
import CFSG.LocalAnalysis.AGLEmbedding.LinTwoCatalog
import CFSG.Quasithin.Vol2.Ch3Sec3InspWalterHolds

namespace CFSG.LocalAnalysis.RankThreeTheoremC.RankOneCent
open CFSG.Open
open CFSG.AGLEmbedding
variable {S : Type} [Group S] [Finite S]

public theorem le_pRank_of_linTwo {p : ℕ} {d : TauCeti.ValidLieTypeIndex} {q : TauCeti.PrimePower}
    (hq : q.p = p) (hd : d.1 = .A 1 q) (e : S ≃* (TauCeti.CFSGIndex.lie d).Group) :
    q.exponent ≤ Open.pRank p (⊤ : Subgroup S) := by
  subst hq
  have : Fact q.p.Prime := ⟨q.prime_p⟩
  obtain ⟨b⟩ := CFSG.AGLEmbedding.nonempty_mulEquiv_psl2GF_of_isLinTwoIndex
    (p := q.p) (n := q.exponent) ⟨q, hd, rfl, rfl⟩
  have h := CFSG.Quasithin.H13.S3320.le_pRank_of_psl2 q.exponent_pos (e.trans b)
  rwa [CFSG.SectionRank.pRank_eq_open_pRank_top] at h

end CFSG.LocalAnalysis.RankThreeTheoremC.RankOneCent
