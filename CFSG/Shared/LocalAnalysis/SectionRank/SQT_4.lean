module

public import CFSG.Open.LocalVocabulary
import CFSG.LocalAnalysis.SectionRank.SQT
import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.BGsection4.lemma_4_5_a

namespace CFSG.LocalAnalysis.RankFourTheoremC.PEmpty.Fact2314

public theorem two_le_pRank_of_not_isCyclic {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) {R : Subgroup G} (hR : IsPGroup p R) (hnc : ¬ IsCyclic R) :
    2 ≤ CFSG.Open.pRank p R := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (IsPGroup p R) := ⟨hR⟩
  obtain ⟨E, -, hcard, hel⟩ := CFSG.lemma_4_5_a hp2 hnc
  have hE : CFSG.Open.IsElemAbelian p E :=
    (CFSG.SectionRank.isElementaryAbelian_iff_isElemAbelian p E).mp hel
  have hE' : CFSG.Open.IsElemAbelian p (E.map R.subtype) :=
    CFSG.SectionRank.isElemAbelian_map hE R.subtype
  have hcard' : Nat.card (E.map R.subtype) = p ^ 2 := by
    rw [Subgroup.card_map_of_injective R.subtype_injective, hcard]
  exact CFSG.SectionRank.le_pRank hp.one_lt (Subgroup.map_subtype_le E) hE' hcard'

end CFSG.LocalAnalysis.RankFourTheoremC.PEmpty.Fact2314

namespace CFSG.LocalAnalysis.RankThreeTheoremC.SmallRankE3
open CFSG.Open
open Subgroup
open scoped MatrixGroups
variable {C : Type} [Group C] [Finite C]

public lemma p622_exists_elemAbelian_nine {R : Subgroup C} (hR : IsPGroup 3 R)
    (hnc : ¬ IsCyclic R) : ∃ A : Subgroup C, A ≤ R ∧ IsElemAbelian 3 A ∧ Nat.card A = 9 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : Fact (IsPGroup 3 R) := ⟨hR⟩
  obtain ⟨S, -, hScard, hSel⟩ := CFSG.lemma_4_5_a (p := 3) (by norm_num) hnc
  refine ⟨S.map R.subtype, ?_, ?_, ?_⟩
  · rintro _ ⟨y, -, rfl⟩
    exact y.2
  · exact (CFSG.SectionRank.isElementaryAbelian_iff_isElemAbelian 3 _).1
      CFSG.IsElementaryAbelian.map_subtype
  · rw [← Nat.card_congr (S.equivMapOfInjective R.subtype R.subtype_injective).toEquiv]
    exact hScard.trans (by norm_num)

end CFSG.LocalAnalysis.RankThreeTheoremC.SmallRankE3
