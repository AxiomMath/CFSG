module

public import CFSG.Open.UniquenessExclusionRankFourMilestoneDefs
import CFSG.LocalAnalysis.PreuniquenessRankFour.Helpers

namespace CFSG.LocalAnalysis.UniqueFourCatalog
open Subgroup
open CFSG.Open
variable {G : Type} [Group G] [Finite G]

public theorem exists_maxLocal_mem_sigma {p : ℕ} (hp : p ∈ uniqueFourBeta G) :
    ∃ M : Subgroup G, uniqueFourIsMaxTwoLocal M ∧ p ∈ uniqueFourSigma M := by
  obtain ⟨B, hB⟩ := CFSG.PreuniquenessRankFour.Helpers.betaFour_has_bmax (G := G) hp
  obtain ⟨U, hU1, hU2, hBU⟩ := hB.2.2
  obtain ⟨M, hNM, hM⟩ := CFSG.PreuniquenessRankFour.Helpers.exists_maximal_twoLocal (G := G)
    (H := Subgroup.normalizer (U : Set G)) ⟨U, hU1, hU2, rfl⟩
  refine ⟨M, hM, ?_⟩
  exact ⟨hp, B, hB, hBU.trans hNM⟩

end CFSG.LocalAnalysis.UniqueFourCatalog
