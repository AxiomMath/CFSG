module

public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.SixteenH154H5Red
public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.SixteenH154H5SumGlue
public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.SixteenH154H5SumOm4
public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.SixteenH154H5SumAlt5
public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.SixteenEightKSumConv
import CFSG.Mathlib.Data.Nat.Prime.Defs

public section

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo

open CFSG.Quasithin CFSG.Open Subgroup CFSG.LocalAnalysis.UniquenessCase.UC22

variable {W : Type} [CommGroup W]

theorem s16h_card_mulAut_alt5_dvd {X : Type} [Group X] (h : UC22.IsAlt X 5) :
    Nat.card (MulAut X) ∣ 120 := by
  obtain ⟨e⟩ := h
  have hsurj : Function.Surjective
      (MulAut.conjNormal (H := alternatingGroup (Fin 5)) :
        Equiv.Perm (Fin 5) →* MulAut (alternatingGroup (Fin 5))) := by
    intro f
    obtain ⟨σ, hσ⟩ := CFSG.AlternatingAutomorphism.exists_perm_conj (α := Fin 5)
      (by decide) f
    exact ⟨σ, by
      refine MulEquiv.ext fun g => Subtype.ext ?_
      rw [MulAut.conjNormal_apply]
      exact (hσ g).symm⟩
  have hdvd := Subgroup.card_dvd_of_surjective
    (f := (MulAut.conjNormal (H := alternatingGroup (Fin 5)) :
      Equiv.Perm (Fin 5) →* MulAut (alternatingGroup (Fin 5)))) hsurj
  calc Nat.card (MulAut X) = Nat.card (MulAut (alternatingGroup (Fin 5))) :=
        Nat.card_congr (MulAut.congr e).toEquiv
    _ ∣ Nat.card (Equiv.Perm (Fin 5)) := hdvd
    _ = 120 := by
        rw [Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_fin]
        norm_num

theorem s16h_H5_row_A5_rank [Finite W] {A L : Subgroup (MulAut W)} {t : MulAut W}
    (hc : s16h_H5Cfg A L t)
    (h : s16h_H5RowA5 L (commSub ⊤ L) (commSub ⊤ L ⊓ fixV L)) :
    ∀ q : ℕ, q.Prime → q ≠ 2 → ∀ E : Subgroup (MulAut W),
      E ≤ A ⊓ normalizer (L : Set (MulAut W)) → IsElemAbelian q E →
      Nat.card ↥(autSub E (commSub ⊤ L)) ≤ q ^ 2 := by
  obtain ⟨k, hk, hsum | hsum⟩ := h
  · obtain ⟨hOM, hS⟩ := hsum
    have hq := hc.comp.2.2
    have hAlt : UC22.IsAlt ↥L 5 := s16k_isAlt_five_of_isOmegaMinus_four hOM
    exact s16h_H5_sum_glue hc
      (N := fun H U Z => NatOmegaMinus H U Z 4 1)
      (fun I hI => s16h_simpleScalar_natOmegaMinus4 hq hOM hI) hk hS
      (InS3.UC49.centerless_range49_center_eq_bot hAlt) (s16h_card_mulAut_alt5_dvd hAlt)
      (fun q hq' hq2 => not_sq_dvd_120 hq' hq2)
  · obtain ⟨hAlt, hS⟩ := hsum
    have hq := hc.comp.2.2
    exact s16h_H5_sum_glue hc
      (N := fun H U Z => AlternatingNatural H U Z 5)
      (fun I hI => s16h_simpleScalar_alt5 hq hAlt hI) hk hS
      (InS3.UC49.centerless_range49_center_eq_bot hAlt) (s16h_card_mulAut_alt5_dvd hAlt)
      (fun q hq' hq2 => not_sq_dvd_120 hq' hq2)

theorem s16h_H5_row_A5 [Finite W] {A L : Subgroup (MulAut W)} {t : MulAut W}
    (hc : s16h_H5Cfg A L t)
    (h : s16h_H5RowA5 L (commSub ⊤ L) (commSub ⊤ L ⊓ fixV L)) :
    s16h_H5Block A L :=
  s16h_H5_block_of_autSub (s16h_H5_row_A5_rank hc h)

end CFSG.LocalAnalysis.UniquenessCase.PartTwo
