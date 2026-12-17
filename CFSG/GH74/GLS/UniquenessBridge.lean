module

public import CFSG.GH74.GLS.Types
public import CFSG.GH74.Uniqueness.Statements
import CFSG.LocalAnalysis.SectionRank.AmbientRank
import CFSG.Shared.LocalAnalysis.SectionRank.SQT_2

public section

namespace CFSG.GH74.GLS

open Subgroup

theorem gammaK_eq_properTwoGenCoreGamma {G : Type*} [Group G] [Finite G] (S : Subgroup G)
    (k : ℕ) : gammaK 2 S k = CFSG.Open.properTwoGenCoreGamma S k := by
  simp only [gammaK, CFSG.Open.properTwoGenCoreGamma, SectionRank.pRank_coe_eq_openPRank]

theorem gammaO_eq_gammaZero {G : Type*} [Group G] [Finite G] (S : Subgroup G) :
    gammaO 2 S = CFSG.GH74.Uniqueness.gammaZero S := by
  simp only [gammaO, CFSG.GH74.Uniqueness.gammaZero, SectionRank.pRank_coe_eq_openPRank]

theorem isTwoUniquenessSubgroup_iff {G : Type*} [Group G] [Finite G] (M : Subgroup G) :
    IsTwoUniquenessSubgroup M ↔ CFSG.GH74.Uniqueness.IsTwoUniquenessSubgroup M := by
  simp only [IsTwoUniquenessSubgroup, CFSG.GH74.Uniqueness.IsTwoUniquenessSubgroup,
    SectionRank.pRank_coe_eq_openPRank, gammaK_eq_properTwoGenCoreGamma, gammaO_eq_gammaZero]

end CFSG.GH74.GLS
