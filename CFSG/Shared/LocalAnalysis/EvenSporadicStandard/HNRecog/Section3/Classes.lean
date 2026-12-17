module

public import CFSG.LocalAnalysis.EvenSporadicStandard.HNRecog.Interface
import CFSG.LocalAnalysis.EvenSporadicStandard.HNRecog.Section3.Classes
import CFSG.LocalAnalysis.EvenSporadicStandard.HNRecog.Section3.Transport

namespace CFSG.EvenSporadicStandard.HNRecog.Section3

public theorem not_isConj_of_isF5Type' (hI : TwoHSInterface) {G : Type} [Group G] {a z : G}
    (h : IsF5Type a z) : ¬ IsConj a z := by
  intro hconj
  have hcard_a : Nat.card ↥(Subgroup.centralizer ({a} : Set G)) =
      2 ^ 11 * 3 ^ 2 * 5 ^ 3 * 7 * 11 := by
    obtain ⟨E, hE⟩ := h.cent_a
    obtain ⟨a', z', b', u', hf⟩ := hI.facts ↥(Gx a) E hE
    exact hf.card_eq
  have hcard_z : Nat.card ↥(Subgroup.centralizer ({z} : Set G)) = 2 ^ 9 * 7200 :=
    card_eq_of_isExtraspecialPlusByA5WrTwo h.cent_z
  have hcard := card_centralizer_eq_of_isConj hconj
  rw [hcard_a, hcard_z] at hcard
  norm_num at hcard

end CFSG.EvenSporadicStandard.HNRecog.Section3
