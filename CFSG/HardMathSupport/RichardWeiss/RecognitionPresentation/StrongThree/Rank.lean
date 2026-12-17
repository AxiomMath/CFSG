module

import CFSG.LocalAnalysis.SectionRank.PRank
public import CFSG.Open.LocalVocabulary
import CFSG.Shared.LocalAnalysis.SectionRank.PRank

public section

namespace CFSG.HardMathSupport.RichardWeiss.RecognitionPresentation.StrongThree

open CFSG.Open

variable {G : Type*} [Group G] [Finite G]

theorem three_dvd_card_of_one_le_pRank {R : Subgroup G} (h : 1 ≤ pRank 3 R) : 3 ∣ Nat.card R := by
  obtain ⟨E, hER, -, hE⟩ := GH74.E2.assembly_pRank_attained Nat.prime_three R
  have : 3 ∣ Nat.card E := by
    rw [hE]
    exact dvd_pow_self 3 (by omega)
  exact this.trans (Subgroup.card_dvd_of_le hER)

end CFSG.HardMathSupport.RichardWeiss.RecognitionPresentation.StrongThree
