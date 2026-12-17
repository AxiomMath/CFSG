module

public import CFSG.Sporadic.Schreier.J4SOutOdd
import CFSG.Shared.Sporadic.Schreier.J4SThree

public noncomputable section

namespace CFSG.AGLEmbeddingD2.Wilson.MaximalityAmbient

open CFSG.Sporadic.J4 CFSG.Sporadic.J4Schreier CFSG.Blueprint CFSG.LocalAnalysis.ComponentInitial
open CFSG.ComponentClassification.OuterAutomorphisms

theorem card_outer_J_eq_one :
    Nat.card (Outer J) = 1 := by
  rw [Nat.eq_one_iff_not_exists_prime_dvd]
  intro p hp hdvd
  by_cases h2 : p = 2
  · subst h2
    exact (Nat.not_even_iff_odd.2 CTU_J4_outer_automorphism_group_odd_order)
      (even_iff_two_dvd.2 hdvd)
  by_cases h3 : p = 3
  · subst h3
    exact RankThree.PartTwo.Sec21.Hering214.not_dvd_three_card_outer_J hdvd
  · have h5 : 5 ≤ p := by
      have := hp.two_le
      rcases Nat.lt_or_ge p 5 with h | h
      · interval_cases p <;> first | omega | exact absurd hp (by decide)
      · exact h
    exact not_dvd_card_outer_J hp h5 hdvd

end CFSG.AGLEmbeddingD2.Wilson.MaximalityAmbient
