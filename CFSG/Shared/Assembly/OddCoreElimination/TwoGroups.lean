module

public import CFSG.Open.LocalVocabulary
import CFSG.Assembly.OddCoreElimination.TwoGroups
import CFSG.LocalAnalysis.LargeEvenClassification.NormalElementary
import CFSG.LocalAnalysis.SectionRank.PRank

namespace CFSG.Assembly.Dichotomy
variable {G : Type*} [Group G] [Finite G]

public theorem exists_elemAbelian_eight {H : Subgroup G} (h : 3 ≤ pRank 2 H) :
    ∃ E : Subgroup G, E ≤ H ∧ IsElemAbelian 2 E ∧ Nat.card E = 8 := by
  obtain ⟨E, hEH, hE, hcard⟩ := CFSG.SectionRank.exists_pRank one_lt_two H
  have hdiv : 2 ^ 3 ∣ Nat.card E := by
    rw [hcard]
    exact Nat.pow_dvd_pow 2 h
  obtain ⟨F, hFcard, -, hFE⟩ := Sylow.exists_subgroup_card_pow_prime_le_le Nat.prime_two
    (H := (⊥ : Subgroup G)) (L := E) (by simp) hdiv bot_le
  exact ⟨F, hFE.trans hEH,
    CFSG.LargeEvenClassification.Helpers.elementary_subgroup_of_le E F hE hFE,
    by simpa using hFcard⟩

end CFSG.Assembly.Dichotomy
