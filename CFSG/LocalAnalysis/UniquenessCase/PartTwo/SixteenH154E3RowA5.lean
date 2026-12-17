module

public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.SixteenH154E3Fix
public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.SixteenH154H5RowA5
public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.SixteenH154E3RowA5A
import CFSG.Mathlib.Data.Nat.Prime.Defs

public section

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo

open CFSG.Quasithin CFSG.Open Subgroup CFSG.LocalAnalysis.UniquenessCase.UC22

variable {W : Type} [CommGroup W] [Finite W]

theorem s16h_H5_row_A5_one {A L : Subgroup (MulAut W)} {t : MulAut W}
    (hc : s16h_H5Cfg A L t) {k : ℕ} (hk : k ≤ 3)
    (h : s16h_H5A5Sum L (commSub ⊤ L) (commSub ⊤ L ⊓ fixV L) k)
    {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hq3 : q ≠ 3 ∨ k ≤ 1) : s16h_BlockBound A L q 1 := by
  have hq168 : ¬ q ∣ 168 ∨ ¬ q ∣ 120 ∨ k ≤ 1 := by
    by_cases hk1 : k ≤ 1
    · exact Or.inr (Or.inr hk1)
    · have hq3' : q ≠ 3 := by
        rcases hq3 with h3 | h3
        · exact h3
        · exact absurd h3 hk1
      by_cases hq168' : q ∣ 168
      · refine Or.inr (Or.inl ?_)
        have hq7 : q = 7 := by
          rcases s16h_prime_dvd_168 hq hq2 hq168' with h3 | h7
          · exact absurd h3 hq3'
          · exact h7
        rw [hq7]
        norm_num
      · exact Or.inl hq168'
  have hb : ∀ E : Subgroup (MulAut W), E ≤ A ⊓ normalizer (L : Set (MulAut W)) →
      IsElemAbelian q E → Nat.card ↥(autSub E (commSub ⊤ L)) ≤ q := by
    intro E hE hEab
    rcases h with ⟨hOM, hS⟩ | ⟨hAlt, hS⟩
    · have hAlt' : UC22.IsAlt ↥L 5 := s16k_isAlt_five_of_isOmegaMinus_four hOM
      have hcenter : Subgroup.center ↥L = ⊥ := InS3.UC49.centerless_range49_center_eq_bot hAlt'
      have hM : Nat.card (MulAut ↥L) ∣ 120 := s16h_card_mulAut_alt5_dvd hAlt'
      exact s16h_H5_sum_glue_one hc (N := fun H U Z => NatOmegaMinus H U Z 4 1)
        (fun I hI => s16h_simpleScalar_natOmegaMinus4 hc.comp.2.2 hOM hI) hk hS hcenter hM
        hq hq2 (not_sq_dvd_120 hq hq2) hq168 E hE hEab
    · have hcenter : Subgroup.center ↥L = ⊥ := InS3.UC49.centerless_range49_center_eq_bot hAlt
      have hM : Nat.card (MulAut ↥L) ∣ 120 := s16h_card_mulAut_alt5_dvd hAlt
      exact s16h_H5_sum_glue_one hc (N := fun H U Z => AlternatingNatural H U Z 5)
        (fun I hI => s16h_simpleScalar_alt5 hc.comp.2.2 hAlt hI) hk hS hcenter hM
        hq hq2 (not_sq_dvd_120 hq hq2) hq168 E hE hEab
  exact s16h_H5_block_of_autSub_one hb

end CFSG.LocalAnalysis.UniquenessCase.PartTwo
