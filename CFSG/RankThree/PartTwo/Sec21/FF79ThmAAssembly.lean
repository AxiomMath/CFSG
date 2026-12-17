module

import CFSG.CharacterTheory.Wreathed.NormalOddIndexFullCenterLayer
public import CFSG.RankThree.PartTwo.Sec21.FF79Vocab

public section

namespace CFSG.RankThree.PartTwo.Sec21.FF79

open CFSG CFSG.RankThree.PartTwo.Sec21
open CFSG.Assembly (KProper InCatalog)
open CFSG.Assembly.RankThreeEven (localRank)

variable {G : Type} [Group G]

theorem pRank_cen_eq_three [Finite G] {b : G} {B : Subgroup G} (hB : IsSylowOf 3 B (Cen b))
    (hB3 : IsElemAb 3 3 B) : CFSG.Open.pRank 3 (Cen b) = 3 := by
  have : IsElementaryAbelian 3 B := hB3.1
  have hel : CFSG.Open.IsElemAbelian 3 B :=
    ⟨hB3.1.toIsMulCommutative, fun x hx => elemPow_eq_one_of_isElementaryAbelian x hx⟩
  apply le_antisymm
  · refine csSup_le' ?_
    rintro k ⟨E, hEC, -, hk⟩
    have h1 : 3 ^ k ∣ Nat.card (Cen b) := hk ▸ Subgroup.card_dvd_of_le hEC
    have h2 := Subgroup.relIndex_mul_card (H := B) (K := Cen b)
    rw [inf_of_le_left hB.1, hB3.2] at h2
    have h3 : 3 ^ k ∣ 3 ^ 3 * B.relIndex (Cen b) := by rw [mul_comm, h2]; exact h1
    have h4 : Nat.Coprime (3 ^ k) (B.relIndex (Cen b)) :=
      (Nat.Coprime.pow_left _ hB.2.2)
    have h5 : 3 ^ k ∣ 3 ^ 3 := h4.dvd_of_dvd_mul_right h3
    exact (Nat.pow_dvd_pow_iff_le_right (by norm_num)).mp h5
  · exact le_csSup (PreuniquenessRankFour.Helpers.pRank_bddAbove 3 Nat.prime_three _)
      ⟨B, hB.1, hel, hB3.2⟩

end CFSG.RankThree.PartTwo.Sec21.FF79
