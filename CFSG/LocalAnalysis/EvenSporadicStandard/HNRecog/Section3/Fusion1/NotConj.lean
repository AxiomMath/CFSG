module

public import CFSG.LocalAnalysis.EvenSporadicStandard.HNRecog.Section3.Transport
public import CFSG.LocalAnalysis.EvenSporadicStandard.HNRecog.Interface

public section

namespace CFSG.EvenSporadicStandard.HNRecog.Section3

open CFSG.EvenSporadicStandard.HNRecog Subgroup

theorem card_centralizer_a_of_isF5Type (hI : TwoHSInterface) {G : Type} [Group G] {a z : G}
    (h : IsF5Type a z) :
    Nat.card ↥(Subgroup.centralizer ({a} : Set G)) = 2 ^ 11 * 3 ^ 2 * 5 ^ 3 * 7 * 11 := by
  obtain ⟨E, hE⟩ := h.cent_a
  obtain ⟨a', z', b, z₁, hF⟩ := hI.facts (centralizer ({a} : Set G)) E hE
  exact hF.card_eq

theorem card_centralizer_z_of_isF5Type {G : Type} [Group G] {a z : G} (h : IsF5Type a z) :
    Nat.card ↥(Subgroup.centralizer ({z} : Set G)) = 2 ^ 9 * 7200 :=
  card_eq_of_isExtraspecialPlusByA5WrTwo h.cent_z

end CFSG.EvenSporadicStandard.HNRecog.Section3