module

public import CFSG.LocalAnalysis.StandardType.GGKGForkSmallRow
public import CFSG.LocalAnalysis.StandardType.GGTableBNbrInnerNineTwF4

public section

namespace CFSG.StandardType

open CFSG CFSG.Assembly

theorem ggKGTwoOn_small :
    GGKGTwoOn (GGKGRowLabel .small) := by
  intro p lab hp hlab hl hs
  obtain ⟨hp5, hn2, h4dvd⟩ := hl
  have hp2 : p ≠ 2 := by omega
  have hp3 : p ≠ 3 := by omega
  obtain ⟨t, l, n⟩ := lab
  dsimp only at hn2
  rcases hs with ht | ht | ht | ht | ht | ht | ht
  · subst ht
    intro Q hQ
    obtain ⟨K, i1, i2, hK, hQ', hpc⟩ :=
      (NbrInnerNine.largeEvenLabelAll_card_lt_G2_all hp hp2 rfl) Q hQ
    have : CharP K 2 := charP_two_of_card hK
    refine ⟨K, i1, i2, hK, hQ', 0, TypeA.ggTorusLift_zero
      (ggKGSm_two_dvd_card_chevG2 (K := K)), ?_⟩
    intro L' _ _ ψ A hA
    exact (ggTorusTBGroup_false_of_card_lt hpc hA).elim
  · subst ht
    intro Q hQ
    have hpq : p = 3 ∨ p ∣ (2 ^ n) ^ 2 - 1 := by
      right
      have h4eq : (4 : ℕ) ^ n = (2 ^ n) ^ 2 := by
        rw [show (4 : ℕ) = 2 * 2 by norm_num, mul_pow, pow_two]
      simpa [h4eq] using h4dvd
    obtain ⟨K, i1, i2, hK, hQ', hpc⟩ :=
      (NbrInnerNine.largeEvenLabelAll_card_lt_triD4_of hp hlab rfl hpq) Q hQ
    have : CharP K 2 := charP_two_of_card (m := n * 3) (by rw [hK, pow_mul])
    set σ := iterateFrobeniusEquiv K 2 n with hσdef
    have hσ : ∀ c, σ c = c ^ 2 ^ n := fun c => by
      rw [hσdef, iterateFrobeniusEquiv_apply, iterateFrobenius_def]
    refine ⟨K, i1, i2, hK, hQ', 0, TypeA.ggTorusLift_zero
      (ggKGSm_two_dvd_card_triD4 hlab.1 hK σ hσ), ?_⟩
    intro L' _ _ ψ A hA
    exact (ggTorusTBGroup_false_of_card_lt hpc hA).elim
  · subst ht
    intro Q hQ
    obtain ⟨K, i1, i2, hK, hQ', hpc⟩ :=
      (NbrInnerNine.largeEvenLabelAll_card_lt_twB2_all hp hp2 hlab rfl) Q hQ
    have hlab' := hlab
    dsimp only [LargeEvenInLambda2] at hlab'
    obtain ⟨-, hodd, hn3⟩ := hlab'.2
    have ha : 1 ≤ (n - 1) / 2 := by omega
    refine ⟨K, i1, i2, hK, hQ', 0, TypeA.ggTorusLift_zero
      (ggKGSm_two_dvd_card_sz ha hK), ?_⟩
    intro L' _ _ ψ A hA
    exact (ggTorusTBGroup_false_of_card_lt hpc hA).elim
  · subst ht
    intro Q hQ
    have hlab' := hlab
    dsimp only [LargeEvenInLambda2] at hlab'
    obtain ⟨-, hodd, hn3⟩ := hlab'.2
    have ha : 1 ≤ (n - 1) / 2 := by omega
    by_cases hpn : p ∣ 2 ^ n - 1
    · obtain ⟨K, i1, i2, hK, hQ', hpc⟩ :=
        (NbrInnerNine.largeEvenLabelAll_card_lt_twF4_sub hp hp2 hlab rfl hpn) Q hQ
      have : CharP K CFSG.LieType.Ree.ReeTag.F4.prime := charP_two_of_card hK
      refine ⟨K, i1, i2, hK, hQ', 0, TypeA.ggTorusLift_zero
        (ggKGSm_two_dvd_card_twF4 ha hK), ?_⟩
      intro L' _ _ ψ A hA
      exact (ggTorusTBGroup_false_of_card_lt hpc hA).elim
    · have hpq : p ∣ 2 ^ n + 1 := by
        have hfac2 : (2 ^ n) ^ 2 - 1 = (2 ^ n + 1) * (2 ^ n - 1) := by
          simpa using Nat.sq_sub_sq (2 ^ n) 1
        have hfac : (2 ^ n - 1) * (2 ^ n + 1) = 4 ^ n - 1 := by
          have h4eq : (4 : ℕ) ^ n = (2 ^ n) ^ 2 := by
            rw [show (4 : ℕ) = 2 * 2 by norm_num, mul_pow, pow_two]
          rw [h4eq, hfac2, Nat.mul_comm (2 ^ n - 1) (2 ^ n + 1)]
        have hdiv : p ∣ (2 ^ n - 1) * (2 ^ n + 1) := by
          rw [hfac]
          exact h4dvd
        exact (hp.dvd_mul.mp hdiv).resolve_left hpn
      have hsplit : LargeEvenSplit p ⟨.twF4, l, n⟩ := by
        right; left
        exact ⟨by simp [LargeEvenUntwisted], by simp, hpq⟩
      obtain ⟨K, i1, i2, hK, hQ', hpc⟩ :=
        (TableBExcSmallRanks.largeEvenLabelAll_card_lt_twF4_of_ne_three hp3 hp hlab rfl
          hsplit) Q hQ
      have : CharP K CFSG.LieType.Ree.ReeTag.F4.prime := charP_two_of_card hK
      refine ⟨K, i1, i2, hK, hQ', 0, TypeA.ggTorusLift_zero
        (ggKGSm_two_dvd_card_twF4 ha hK), ?_⟩
      intro L' _ _ ψ A hA
      exact (ggTorusTBGroup_false_of_card_lt hpc hA).elim
  · subst ht
    have hlab' := hlab
    dsimp only [LargeEvenInLambda2] at hlab'
    exact absurd hlab'.2.2 (by omega)
  · subst ht
    have hlab' := hlab
    dsimp only [LargeEvenInLambda2] at hlab'
    exact absurd hlab'.2.2 (by omega)
  · subst ht
    have hlab' := hlab
    dsimp only [LargeEvenInLambda2] at hlab'
    exact absurd hlab'.2.2 (by omega)

end CFSG.StandardType

end
