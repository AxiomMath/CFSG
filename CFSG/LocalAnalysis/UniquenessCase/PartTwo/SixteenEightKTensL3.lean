module

public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.SixteenEightKCtx
import CFSG.LocalAnalysis.UniquenessCase.PartTwo.SixteenL3Wr
import CFSG.LocalAnalysis.UniquenessCase.PartTwo.FifteenSixPrime
import CFSG.Quasithin.Background.HL3WrNPrime
import CFSG.Shared.LocalAnalysis.SectionRank.SQT_2
import CFSG.Shared.Quasithin.Background.HL3WrNPrime

public section

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo

open CFSG.Quasithin CFSG.Quasithin.H CFSG.Quasithin.H.L3Wr CFSG.Quasithin.H13 CFSG.Open Subgroup
  CFSG.LocalAnalysis.UniquenessCase.UC22

variable {G : Type} [Group G] [Finite G] {D : Data G} {V₀ V L : Subgroup G}
  {hV : IsElemAbelian 2 V}

theorem s16k_card_mbar_dvd_of_tensor_l3 (h : S16kBase D V₀ V L hV)
    (hT : NatTensor (lBar V₀ V hV L) (commSub ⊤ (lBar V₀ V hV L)) ⊥ 3 1) :
    Nat.card (Mbar D.M V₀ V hV) ∣ 2 * 168 ^ 2 := by
  rw [h.comm_top] at hT
  obtain ⟨K, _, _, hK, hmodel⟩ := hT
  have hK2 : Nat.card K = 2 := by simpa using hK
  have hreal : (tensorPairModel SL32 SL32).RealizesMod (lBar V₀ V hV L) :=
    tensorNat_realizes_zmod_two hK2 hmodel
  exact Sixteen21.card_mbar_dvd_of_realizes hreal h.mBar_le_normalizer

theorem s16k_false_of_tensor_l3 (h : S16kBase D V₀ V L hV)
    (hT : NatTensor (lBar V₀ V hV L) (commSub ⊤ (lBar V₀ V hV L)) ⊥ 3 1) : False := by
  obtain ⟨p, hpσ⟩ := h.exists_sig
  obtain ⟨hpp, hp2⟩ := D.sig_prime p hpσ
  have h3 := h.three_le_pRank hpσ
  have : Finite (MulAut (Vtil V₀ V hV)) := MulEquiv.finite_left
  obtain ⟨E, hEM, -, hEcard⟩ :=
    c23_exists_elemAbelian_card_pow (G := MulAut (Vtil V₀ V hV)) (M := Mbar D.M V₀ V hV)
      (k := 3) hpp (by rw [UniqueFourCatalog.groupPRank_eq_pRank]; exact h3)
  have hdvd : p ^ 3 ∣ 2 * 168 ^ 2 := by
    rw [← hEcard]
    exact (Subgroup.card_dvd_of_le hEM).trans (s16k_card_mbar_dvd_of_tensor_l3 h hT)
  exact s15_Six_not_pow_three_dvd hpp hp2 hdvd

end CFSG.LocalAnalysis.UniquenessCase.PartTwo
