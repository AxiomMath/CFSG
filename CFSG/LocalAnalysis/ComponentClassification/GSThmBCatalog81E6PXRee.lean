module

public import CFSG.LocalAnalysis.ComponentClassification.GSThmBCatalog81E6PXT

public section

namespace CFSG.ComponentClassification.GSThmB

namespace P211X

open CFSG Subgroup CFSG.ComponentClassification.UnbalancedLayer P211

theorem p211For_ree :
    P211For fun G _ => ∃ f : ℕ, Blueprint.LieModel G .twistedG2 0 3 f := by
  intro X _ _ hsimp hC ⟨f₀, hLie⟩ p f hp hp2 hf a J D _ _ _ _ hJt _ hDJ hDsyl hbound b K hb
    hb1 hKC hK hKt
  exfalso
  have hR : Blueprint.ReeTitsModel (generalizedFitting X) .twistedG2 3 f₀ := by
    rcases hLie with ⟨ht, -⟩ | ⟨-, ht, -⟩ | ⟨-, -, h⟩ | ⟨-, ht, -⟩
    · exact absurd ht (by decide)
    · exact absurd ht (by decide)
    · exact h
    · exact absurd ht (by decide)
  obtain ⟨-, hsolv, -⟩ := LieType.Ree.small_Ree_model_Schreier _ 3 f₀ hR
  obtain ⟨n, hn⟩ := exists_derivedSeries_le_of_isSolvable (OuterAutomorphisms.inner _) hsolv
  have hKF : K ≤ generalizedFitting X :=
    le_fstar_of_perfect hC (MulEquiv.refl _) hn (GH74.GLS.Stage2.Final.Thm6.L2011.perfect_of_pCompIn hKC hK)
  obtain ⟨k, -, hcard⟩ := GH74.card_of_lieModel_twistedG2 hLie
  obtain ⟨hm3, hKv, -⟩ := p211_two_adic hp hp2 hf hJt hDJ hDsyl hbound hKt
  have h16 : 16 ∣ Open.ordRee (3 ^ (2 * k + 1)) := by
    rw [← hcard]
    refine dvd_trans ?_ ((pow_dvd_card_of_v2 hKv).trans (Subgroup.card_dvd_of_le hKF))
    exact pow_dvd_pow 2 (by omega : 4 ≤ 2 * padicValNat 2 ((p ^ f) ^ 2 - 1))
  exact not_sixteen_dvd_ordRee k h16

end P211X

end CFSG.ComponentClassification.GSThmB
