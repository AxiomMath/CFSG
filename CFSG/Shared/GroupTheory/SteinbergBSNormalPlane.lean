module

public import CFSG.Open.LocalVocabulary
import CFSG.GroupTheory.SteinbergBSNormalPlane
import CFSG.LocalAnalysis.SectionRank.SQT

namespace CFSG.LocalAnalysis.RankFourTheoremC.PEmpty
open CFSG.Open
open Subgroup
variable {G : Type} [Group G] [Finite G]

public theorem p65r2_relIndex_centralizer_le {p : ℕ} (hp : p.Prime) {R U : Subgroup G}
    (hR : IsPGroup p R) (hUR : U ≤ R) (hRU : R ≤ normalizer (U : Set G)) (hU : IsElemAbelian p U)
    (hUc : Nat.card U = p ^ 2) : (centralizer (U : Set G)).relIndex R ≤ p := by
  have : Fact p.Prime := ⟨hp⟩
  have hUn : (U.subgroupOf R).Normal := (normal_subgroupOf_iff_le_normalizer hUR).mpr hRU
  have : CFSG.IsElementaryAbelian p U :=
    (CFSG.SectionRank.isElementaryAbelian_iff_isElemAbelian p U).2 hU
  have : CFSG.IsElementaryAbelian p (U.subgroupOf R) := CFSG.IsElementaryAbelian.subgroupOf hUR
  have hcard : Nat.card (U.subgroupOf R) = p ^ 2 :=
    (Nat.card_congr (subgroupOfEquivOfLe hUR).toEquiv).trans hUc
  have h := CFSG.GroupTheory.SteinbergBS.index_centralizer_le hR (U.subgroupOf R) hcard
  have heq : (centralizer (U : Set G)).subgroupOf R =
      centralizer ((U.subgroupOf R : Subgroup R) : Set R) := by
    ext g
    simp only [mem_subgroupOf, mem_centralizer_iff, SetLike.mem_coe]
    constructor
    · intro hg h hh
      exact Subtype.ext (hg h hh)
    · intro hg h hh
      exact congrArg Subtype.val (hg ⟨h, hUR hh⟩ hh)
  rw [Subgroup.relIndex, heq]
  exact h

end CFSG.LocalAnalysis.RankFourTheoremC.PEmpty
