module

public import CFSG.LocalAnalysis.RankThreeTheoremC.AGL81ICitedHyp111
public import CFSG.LocalAnalysis.RankThreeUC.AGL81CNineOne
import CFSG.LocalAnalysis.RankThreeTheoremC.AGL81NineEightBridge
import CFSG.LocalAnalysis.RankThreeUC.AGL81CNineEightB

public section

namespace CFSG.LocalAnalysis.RankThreeTheoremC.Hyp111

open CFSG.Open CFSG.AGLEmbedding CFSG.RankThreeCoreUniqueness.Helpers CFSG.LocalAnalysis.RankThreeUC

variable {G : Type} [Group G] [Finite G]

namespace NineEightFour

theorem standingGen_of_setting (hS : Setting G) : CFSG.LocalAnalysis.AGL81TheoremCD.StandingGen G :=
  ⟨hS.simple, hS.nonab, hS.kProper, hS.charTwo, hS.rank.symm.le⟩

theorem exists_nineCore {p : ℕ} {P : Sylow p G} {M H₁ R₁ H₀ Q₀ : Subgroup G} (hS : Setting G)
    (he : D1Escape p P M H₁ R₁) (hQ : IsAGLQ p M Q₀) (hQH : Q₀ ≤ H₀)
    (hH₀ : GLBIsMaxTwoLocal H₀) (hH₀M : ¬ H₀ ≤ M) :
    ∃ (k : ℕ) (E : Subgroup G), AGL81C.NineCore G M p Q₀ H₀ E k := by
  have := hS.simple
  obtain ⟨k, E, hE⟩ := exists_isStdE_of_isAGLQ he hQ
  exact ⟨k, E, standingGen_of_setting hS, he.maxTwoLocal_M, he.prime, he.ne_two, hQ.1, hQ.2.1,
    ⟨RankThreeEvenClassification.Helpers.twoLocal_ne_top hS.nonab _ hH₀.1, hQH, hH₀M⟩, hE⟩

end NineEightFour

theorem agl81NineEightFour_holds : AGL81NineEightFour G := by
  intro hS p P M H₁ R₁ he H₀ Q₀ hQ hQH hH₀ hH₀M _ hb3
  have : Fact p.Prime := ⟨he.prime⟩
  obtain ⟨k, E, hcore⟩ := NineEightFour.exists_nineCore hS he hQ hQH hH₀ hH₀M
  have h3 : pCoreOf 2 (H₀ ⊓ M) = pCoreOf 2 H₀ := by
    by_cases hJ : AGL81C.pLayerIn p H₀ ≤ M
    · exact hcore.nineEight_one hJ
    have hO : (primeComplementCore (G := H₀) p).map H₀.subtype ≤ M := by
      rw [← AGL81C.relPPrimeCore_eq_map_self he.prime]
      exact hcore.relPPrimeCore_le
    exact hcore.nineEight_three_of_le (sSup_invTwoSubgroups_le_xSub hJ hO hb3)
  have hle : pCoreOf 2 H₀ ≤ M := h3 ▸ (pCoreOf_le 2 _).trans inf_le_right
  have hpair : TwoLocalPair M H₀ := ⟨he.maxTwoLocal_M, hH₀, hH₀M, hle⟩
  exact ⟨h3, hpair.twoCore_M_le h3, hle⟩

end CFSG.LocalAnalysis.RankThreeTheoremC.Hyp111
