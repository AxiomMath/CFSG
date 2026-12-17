module

public import CFSG.LocalAnalysis.RankThreeUC.K518HAFam

public section

namespace CFSG.LocalAnalysis.RankThreeUC.S15.K518H

open CFSG.Open CFSG.LieType.Universal CFSG.LieType.Universal.Unitary CFSG.LieType.Steinberg
  CFSG.LieType.CurtisTits CFSG.AGLEmbedding.ParabHub CFSG.LieType.BorelTits
  CFSG.AGLEmbeddingD2.Tits.GN516 CFSG.LieType.Universal.Unitary.SUExtras

section SU

variable {F : Type} [Field F] [Finite F] [CharP F 2] {f : ℕ} (hF : Nat.card F = (2 ^ f) ^ 2)
  {n : ℕ}


include hF in
private theorem hasRkModel_su (hf : 1 ≤ f) (hn : 4 ≤ n) {Y : Type} [Group Y]
    (e : Y ≃* StatedProj (StatedSU n (2 ^ f) F)) : HasRkModel Y := by
  classical
  obtain ⟨ζ, hζ⟩ := exists_traceZero_ne_zero hF
  have h := borelQuotient_su hF (by omega) ζ hζ e
  have key : ∀ i : Fin (n / 2),
      (RkKind ↥(rankOne (rootDatum hF n).rootGroup i) ∧
        Subgroup.center (SU (unitaryInvolution F 2 f) n) ⊓ rankOne (rootDatum hF n).rootGroup i = ⊥ ∧
        Nat.card F - 1 ∣ Nat.card ↥(rankOne (rootDatum hF n).rootGroup i)) ∧
      (Subgroup.center ↥(rankOne (rootDatum hF n).rootGroup i) = ⊥ ∨
        (¬ i.val + 1 < n / 2 ∧ ¬ Even n)) := by
    intro i
    by_cases hk : i.val + 1 < n / 2
    · have e1 : Matrix.SpecialLinearGroup (Fin 2) F ≃* ↥(rankOne (rootDatum hF n).rootGroup i) :=
        (rankOneShortEquiv (hσ := unitaryInvolution_involutive hF) hk).symm
      obtain ⟨h1, h2, h3, h4⟩ := nodeData_of_sl2 h e1 (UniquenessCase.PartOne.Theorem82E3.pred_dvd_sq_sub_one _)
      exact ⟨⟨h1, center_inf_eq_bot_of_center_eq_bot h4, h3⟩, Or.inl h4⟩
    · by_cases he : Even n
      · obtain ⟨z, hz0, hz⟩ := exists_unitaryInvolution_eq_neg hF
        have e1 : Matrix.SpecialLinearGroup (Fin 2) (fixedSubfield F 2 f) ≃*
            ↥(rankOne (rootDatum hF n).rootGroup i) :=
          (hypEquiv (p := 2) (f := f) hz0 (by simpa using hz)).trans
            (rankOneLastEvenEquiv hF he hk).symm
        have hM : Nat.card F - 1 ∣ Nat.card (fixedSubfield F 2 f) ^ 2 - 1 := by
          rw [card_fixedSubfield hF, hF]
        obtain ⟨h1, h2, h3, h4⟩ := nodeData_of_sl2 h e1 hM
        exact ⟨⟨h1, center_inf_eq_bot_of_center_eq_bot h4, h3⟩, Or.inl h4⟩
      · have hn5 : 5 ≤ n := by
          obtain ⟨r, hr⟩ := Nat.not_even_iff_odd.mp he
          omega
        have e1 := rankOneLastOddEquiv (p := 2) (f := f) hF he hk
        refine ⟨⟨Or.inr ⟨F, inferInstance, inferInstance, inferInstance, f, hf, hF, ⟨e1⟩⟩, ?_, ?_⟩,
          Or.inr ⟨hk, he⟩⟩
        · refine eq_bot_iff.2 fun z hz => ?_
          rw [Subgroup.mem_bot]
          exact su_center_inf_rankOne_last hF hn5 he hk hz.1 hz.2
        · have hc1 : Nat.card ↥(rankOne (rootDatum hF n).rootGroup i) =
              Nat.card (SU (unitaryInvolution F 2 f) 3) := Nat.card_congr e1.toEquiv
          rw [hc1, card_SU_three (p := 2) (f := f) hF, hF]
          exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  refine hasRkModel_of_nodes h (fun i => ⟨(key i).1.1,
    ker_inf_eq_bot_of_center_inf h (key i).1.2.1, (key i).1.2.2⟩) fun i j hij => ?_
  rcases (key i).2 with hi | ⟨hi1, hi2⟩
  · exact Or.inl hi
  · rcases (key j).2 with hj | ⟨hj1, hj2⟩
    · exact Or.inr hj
    · exfalso
      apply hij
      apply Fin.ext
      have := i.isLt
      have := j.isLt
      omega

end SU

theorem hasRkModel_of_model_psu {Y : Type} [Group Y] {n f : ℕ}
    (h : CFSG.Assembly.LowTwoRank.StatedClassicalModel Y .PSU n 2 f) (hn4 : 4 ≤ n) :
    HasRkModel Y := by
  obtain ⟨⟨-, hf, hn, -⟩, F, hF, hFfin, hcard, ⟨e⟩⟩ := h
  have := Fintype.ofFinite F
  have : CharP F 2 := charP_of_card_eq_prime_pow (f := f * 2)
    (by rw [← Nat.card_eq_fintype_card, hcard, pow_mul])
  exact hasRkModel_su hcard hf hn4 e

end CFSG.LocalAnalysis.RankThreeUC.S15.K518H

end
