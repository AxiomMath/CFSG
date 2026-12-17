module

public import CFSG.LocalAnalysis.AGLEmbeddingD2.Tits.MsideParabolicEscape.ThreeRankExc
import CFSG.Mathlib.Order.Hom.PowersetCard

public section

namespace CFSG.AGLEmbeddingD2.Tits.MsideParabolicEscape.ThreeRank


open CFSG.Open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley TauCeti
  CFSG.TauCetiBridge CFSG.TauCetiBridge.Even

set_option linter.unusedSectionVars false



theorem two_le_pRank_three_exc_f4 {S : Type} [Group S] [Finite S] (q : PrimePower)
    (hv : (LieTypeIndex.F4 q).Valid) (e : S ≃* ValidLieTypeIndex.Group ⟨.F4 q, hv⟩) :
    2 ≤ CFSG.Open.pRank 3 (⊤ : Subgroup S) := by
  obtain ⟨K, _, _, ⟨φ⟩⟩ := exists_untwisted_model chevalleyBridgesAll.f4 q hv e
  have := four_le_pRank_three_adjointQuotient_any (τ := .F4) (Or.inl rfl) (K := K)
  rw [← CFSG.SectionRank.pRank_top_eq_of_mulEquiv (by norm_num) φ] at this
  omega

theorem two_le_pRank_three_exc_e6 {S : Type} [Group S] [Finite S] (q : PrimePower)
    (hv : (LieTypeIndex.E6 q).Valid) (e : S ≃* ValidLieTypeIndex.Group ⟨.E6 q, hv⟩) :
    2 ≤ CFSG.Open.pRank 3 (⊤ : Subgroup S) := by
  obtain ⟨K, _, _, ⟨φ⟩⟩ := exists_untwisted_model chevalleyBridgesAll.e6 q hv e
  have := four_le_pRank_three_adjointQuotient_any (τ := .E6) (Or.inr (Or.inl rfl)) (K := K)
  rw [← CFSG.SectionRank.pRank_top_eq_of_mulEquiv (by norm_num) φ] at this
  omega

theorem two_le_pRank_three_exc_e7 {S : Type} [Group S] [Finite S] (q : PrimePower)
    (hv : (LieTypeIndex.E7 q).Valid) (e : S ≃* ValidLieTypeIndex.Group ⟨.E7 q, hv⟩) :
    2 ≤ CFSG.Open.pRank 3 (⊤ : Subgroup S) := by
  obtain ⟨K, _, _, ⟨φ⟩⟩ := exists_untwisted_model chevalleyBridgesAll.e7 q hv e
  have := four_le_pRank_three_adjointQuotient_any (τ := .E7) (Or.inr (Or.inr (Or.inl rfl)))
    (K := K)
  rw [← CFSG.SectionRank.pRank_top_eq_of_mulEquiv (by norm_num) φ] at this
  omega

theorem two_le_pRank_three_exc_e8 {S : Type} [Group S] [Finite S] (q : PrimePower)
    (hv : (LieTypeIndex.E8 q).Valid) (e : S ≃* ValidLieTypeIndex.Group ⟨.E8 q, hv⟩) :
    2 ≤ CFSG.Open.pRank 3 (⊤ : Subgroup S) := by
  obtain ⟨K, _, _, ⟨φ⟩⟩ := exists_untwisted_model chevalleyBridgesAll.e8 q hv e
  have := four_le_pRank_three_adjointQuotient_any (τ := .E8) (Or.inr (Or.inr (Or.inr rfl)))
    (K := K)
  rw [← CFSG.SectionRank.pRank_top_eq_of_mulEquiv (by norm_num) φ] at this
  omega

theorem two_le_pRank_three_exc_g2 {S : Type} [Group S] [Finite S] (q : PrimePower)
    (hv : (LieTypeIndex.G2 q).Valid) (e : S ≃* ValidLieTypeIndex.Group ⟨.G2 q, hv⟩) :
    2 ≤ CFSG.Open.pRank 3 (⊤ : Subgroup S) := by
  obtain ⟨K, _, _, ⟨φ⟩⟩ := exists_untwisted_model chevalleyBridgesAll.g2 q hv e
  have := two_le_pRank_three_adjointQuotient_G2 (K := K)
  rw [← CFSG.SectionRank.pRank_top_eq_of_mulEquiv (by norm_num) φ] at this
  omega

theorem two_le_pRank_three_exc_reeG2 {S : Type} [Group S] [Finite S] (m : ℕ)
    (hv : (LieTypeIndex.reeG2 m).Valid) (e : S ≃* ValidLieTypeIndex.Group ⟨.reeG2 m, hv⟩) :
    2 ≤ CFSG.Open.pRank 3 (⊤ : Subgroup S) := by
  have hmod := CFSG.RankThree.PartOne.CTP.reeTitsModel_reeG2 m ⟨hv, ⟨e⟩⟩
  obtain ⟨-, h3, hr⟩ := CFSG.SectionRank.smallReeModel_rank hmod
  omega


end CFSG.AGLEmbeddingD2.Tits.MsideParabolicEscape.ThreeRank
