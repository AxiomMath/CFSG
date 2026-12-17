module

public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.SixteenDefs
import CFSG.RankThree.GF2n.Stroth80.Sec41iii

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Open
open Subgroup

public theorem _root_.CFSG.LocalAnalysis.UniquenessCase.PartTwo.s16h_E3RowSL4_center_eq_bot_of_isSLn_two {X : Type} [Group X] [Finite X] {a : ℕ}
    (h : IsSLn X 2 a) : Subgroup.center X = ⊥ := by
  obtain ⟨K, hKf, hKfin, hKcard, ⟨e⟩⟩ := h
  let : Field K := hKf
  let : Finite K := hKfin
  let : Fintype K := Fintype.ofFinite K
  have h2le : 2 ≤ Nat.card K := Finite.one_lt_card
  have ha : 1 ≤ a := by
    rcases Nat.eq_zero_or_pos a with h0 | hpos
    · exfalso
      rw [h0] at hKcard
      rw [pow_zero] at hKcard
      omega
    · exact hpos
  have hKeven : Fintype.card K % 2 = 0 := by
    rw [Fintype.card_eq_nat_card, hKcard]
    exact Nat.dvd_iff_mod_eq_zero.mp (dvd_pow_self 2 (by omega))
  have hchar : ringChar K = 2 :=
    (FiniteField.even_card_iff_char_two (F := K)).mpr hKeven
  have : CharP K 2 := hchar ▸ ringChar.charP K
  have hKcenter : Subgroup.center ↥(StatedSL 2 K) = ⊥ :=
    CFSG.RankThree.GF2n.Stroth80.center_statedSL_two_eq_bot
  have hcard : Nat.card ↥(Subgroup.center X) = 1 := by
    rw [Nat.card_congr (Subgroup.centerCongr e).toEquiv, hKcenter]
    simp
  exact Subgroup.card_eq_one.mp hcard

end CFSG.LocalAnalysis.UniquenessCase.PartTwo
