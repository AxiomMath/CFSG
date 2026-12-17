module

public import CFSG.GroupTheory.ABGLocalTools.Basic
public import CFSG.Open.LocalVocabulary
import CFSG.LocalAnalysis.PreuniquenessRankFour.SamePrimeAction

namespace CFSG.LocalAnalysis.RankFourTheoremC
open CFSG.Open
open Subgroup
variable {G : Type} [Group G] [Finite G]

public theorem pRank_eq_of_isSylowOf {p : ℕ} (hp : p.Prime) {Y S : Subgroup G}
    (hS : CFSG.ABGLocalTools.IsSylowOf p S Y) : Open.pRank p S = Open.pRank p Y := by
  obtain ⟨T, rfl⟩ := hS
  rw [CFSG.PreuniquenessRankFour.Helpers.pRank_map_of_injective p hp Y.subtype
    Y.subtype_injective, CFSG.PreuniquenessRankFour.Helpers.pRank_sylow_eq_globalRank p hp T,
    ← CFSG.PreuniquenessRankFour.Helpers.pRank_map_of_injective p hp Y.subtype
      Y.subtype_injective (⊤ : Subgroup Y), ← MonoidHom.range_eq_map, Subgroup.range_subtype]

end CFSG.LocalAnalysis.RankFourTheoremC
