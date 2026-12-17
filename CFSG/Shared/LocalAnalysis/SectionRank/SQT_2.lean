module

public import CFSG.Foundations.Basic
public import CFSG.Open.LocalVocabulary
import CFSG.LocalAnalysis.SectionRank.SQT
import CFSG.LocalAnalysis.SectionRank.SubgroupRank

namespace CFSG.SectionRank
variable {G : Type*} [Group G] [Finite G]

public theorem pRank_coe_eq_openPRank (p : ℕ) (H : Subgroup G) :
    CFSG.pRank p H = CFSG.Open.pRank p H :=
  (pRank_eq_open_pRank_top p H).trans (pRank_eq_pRank_top_subgroup H).symm

end CFSG.SectionRank

namespace CFSG.LocalAnalysis.RankThreeUC.AGL81C

public theorem open_pRank_eq {G : Type*} [Group G] [Finite G] (p : ℕ) (H : Subgroup G) :
    CFSG.Open.pRank p H = CFSG.pRank p ↥H := by
  rw [CFSG.SectionRank.pRank_eq_pRank_top_subgroup, ← CFSG.SectionRank.pRank_eq_open_pRank_top]

end CFSG.LocalAnalysis.RankThreeUC.AGL81C

namespace CFSG.LocalAnalysis.UniqueFourCatalog
open Subgroup
open CFSG.Open
variable {G : Type} [Group G] [Finite G]

public theorem groupPRank_eq_pRank (p : ℕ) (E : Subgroup G) :
    CFSG.pRank p E = CFSG.Open.pRank p E := by
  rw [CFSG.SectionRank.pRank_eq_open_pRank_top, ← CFSG.SectionRank.pRank_eq_pRank_top_subgroup]

end CFSG.LocalAnalysis.UniqueFourCatalog
