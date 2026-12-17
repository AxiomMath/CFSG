module

public import CFSG.Quasithin.Vol2.Ch3B513NBasic

public section

namespace CFSG.Quasithin.B513N

variable {W : Type} [CommGroup W] [Finite W]

theorem hasGood_of_offender_le (hW : ∀ w : W, w ^ 2 = 1) {G D : Subgroup (MulAut W)}
    (hD : IsFFStarMin G D) {S : Subgroup W} (hS : commV D ≤ S)
    (hcard : Nat.card ↥(fixV D ⊓ S) ≤ Nat.card D ^ 2) : HasGood G := by
  have hquad : IsQuadratic D := B1_4_3 hW hD
  exact ⟨D, hD.1.1, hD.1.2.1, hD.1.2.2.1, Or.inr ⟨hquad,
    (Subgroup.card_le_of_le (le_inf hquad hS)).trans hcard⟩⟩

theorem hasGood_of_offender_small (hW : ∀ w : W, w ^ 2 = 1) {G D : Subgroup (MulAut W)}
    (hD : IsFFStarMin G D) {S : Subgroup W} (hS : commV D ≤ S)
    (hcard : Nat.card ↥(fixV D ⊓ S) ≤ 2 ^ 6) : HasGood G := by
  by_cases h4 : (fixV D).index ≤ 4
  · exact hasGood_of_isFFStarMin hW hD h4
  · push Not at h4
    have hidx : 8 ≤ (fixV D).index := by
      rw [B1.index_eq_two_pow hW] at h4 ⊢
      have : 2 < rkIdx (fixV D) := by
        by_contra hle
        push Not at hle
        have : 2 ^ rkIdx (fixV D) ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) hle
        omega
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ rkIdx (fixV D) := Nat.pow_le_pow_right (by norm_num) this
    have hD8 : 8 ≤ Nat.card D := hidx.trans (QuasithinUnique.B42A57.index_fixV_le hD.1)
    refine hasGood_of_offender_le hW hD hS (hcard.trans ?_)
    calc 2 ^ 6 = 8 ^ 2 := by norm_num
      _ ≤ Nat.card D ^ 2 := Nat.pow_le_pow_left hD8 2

end CFSG.Quasithin.B513N
