module

public import CFSG.LocalAnalysis.StandardType.GGRealKG
public import CFSG.LocalAnalysis.StandardType.GGKGForkRows
public import CFSG.LocalAnalysis.StandardType.GGRealKGOmegaRow
import CFSG.LocalAnalysis.StandardType.GGKGForkOneDone
import CFSG.LocalAnalysis.StandardType.GGRealKGLinNsRoot
import CFSG.LocalAnalysis.StandardType.GGRealKGSpRoot
import CFSG.LocalAnalysis.StandardType.GGRealKGUSplitRoot
import CFSG.LocalAnalysis.StandardType.GGTableBNbrInnerNineTwF4

public section

namespace CFSG.StandardType

open CFSG CFSG.Assembly

namespace RealKGFive

end RealKGFive

open RealKGFive in
theorem ggRealRootSL2On_small :
    GGRealRootSL2On fun p lab => 5 ≤ p ∧ GGKGRowLabel .small p lab := by
  intro p lab hp hlab hl hs
  obtain ⟨hp5, hs⟩ := hs
  have hp2 : p ≠ 2 := hl.1
  have hn2 : 2 ≤ lab.n := hl.2.1
  have hdvd := ggKG_dvd_of_lattice hp ⟨hp5, hl.2.1, hl.2.2⟩
  obtain ⟨t, l, n⟩ := lab
  dsimp only at hn2 hdvd
  rcases hs with ht | ht | ht | ht | ht | ht | ht <;> dsimp only at ht <;> subst ht
  · intro Q hQ
    obtain ⟨K, i1, i2, hK, hQ', hpc⟩ :=
      (NbrInnerNine.largeEvenLabelAll_card_lt_G2_all (lab := ⟨.G2, l, n⟩) hp hp2 rfl) Q hQ
    have : CharP K 2 := charP_two_of_card hK
    refine ⟨K, i1, i2, hK, hQ', 0, TypeA.ggTorusLift_zero (ggKGSm_two_dvd_card_chevG2 (K := K)), ?_⟩
    intro L' _ _ ψ A hA
    exact (ggTorusTBGroup_false_of_card_lt hpc hA).elim
  · have hpq : p ∣ (2 ^ n) ^ 2 - 1 := by
      rw [← pow_mul, mul_comm, pow_mul]
      exact hl.2.2
    intro Q hQ
    obtain ⟨K, i1, i2, hK, hQ', hpc⟩ :=
      (NbrInnerNine.largeEvenLabelAll_card_lt_triD4_of hp hlab rfl (Or.inr hpq)) Q hQ
    have : CharP K 2 := charP_two_of_card (m := n * 3) (by rw [hK, pow_mul])
    set σ := iterateFrobeniusEquiv K 2 n with hσdef
    have hσ : ∀ c, σ c = c ^ 2 ^ n := fun c => by
      rw [hσdef, iterateFrobeniusEquiv_apply, iterateFrobenius_def]
    refine ⟨K, i1, i2, hK, hQ', 0, TypeA.ggTorusLift_zero (ggKGSm_two_dvd_card_triD4 hlab.1 hK σ hσ), ?_⟩
    intro L' _ _ ψ A hA
    exact (ggTorusTBGroup_false_of_card_lt hpc hA).elim
  · intro Q hQ
    obtain ⟨K, i1, i2, hK, hQ', hpc⟩ :=
      (NbrInnerNine.largeEvenLabelAll_card_lt_twB2_all hp hp2 hlab rfl) Q hQ
    have hn3 : 3 ≤ n := hlab.2.2.2
    have ha : 1 ≤ (n - 1) / 2 := by omega
    refine ⟨K, i1, i2, hK, hQ', 0, TypeA.ggTorusLift_zero (ggKGSm_two_dvd_card_sz ha hK), ?_⟩
    intro L' _ _ ψ A hA
    exact (ggTorusTBGroup_false_of_card_lt hpc hA).elim
  · have hcard : LargeEvenLabelAll ⟨.twF4, l, n⟩ fun R _ I _ => ∀ X : Subgroup (MulAut R),
        (X : Set (MulAut R)) ⊆ I → IsElemAbelian p X → Nat.card X < p ^ 3 := by
      rcases hdvd with h | h
      · exact NbrInnerNine.largeEvenLabelAll_card_lt_twF4_sub hp hp2 hlab rfl h
      · exact TableBExcSmallRanks.largeEvenLabelAll_card_lt_twF4_of_ne_three (by omega) hp hlab
          rfl (Or.inr (Or.inl ⟨id, by simp, h⟩))
    intro Q hQ
    obtain ⟨K, i1, i2, hK, hQ', hpc⟩ := hcard Q hQ
    have hn3 : 3 ≤ n := hlab.2.2.2
    have ha : 1 ≤ (n - 1) / 2 := by omega
    have : CharP K CFSG.LieType.Ree.ReeTag.F4.prime := charP_two_of_card hK
    refine ⟨K, i1, i2, hK, hQ', 0, TypeA.ggTorusLift_zero (ggKGSm_two_dvd_card_twF4 ha hK), ?_⟩
    intro L' _ _ ψ A hA
    exact (ggTorusTBGroup_false_of_card_lt hpc hA).elim
  all_goals
    have h1 : n = 1 := hlab.2.2
    omega

end CFSG.StandardType

end
