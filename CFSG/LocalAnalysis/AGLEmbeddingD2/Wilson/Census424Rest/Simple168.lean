module

public import CFSG.LocalAnalysis.AGLEmbeddingD2.Wilson.Census424Rest.SolvableKit
import CFSG.Mathlib.Algebra.Group.Subgroup.Finite

public section

namespace CFSG.AGLEmbeddingD2.Wilson.Census424Rest

theorem eq_one_of_simple_card_seven_mul {Q : Type*} [Group Q] [Finite Q] [IsSimpleGroup Q]
    {m : ℕ} (hQ : Nat.card Q = 7 * m) (hm : m ∣ 12) : m = 1 := by
  obtain ⟨P, hPn, hPc⟩ := exists_normal_card_seven hQ hm
  have := hPn
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal P with hb | ht
  · rw [hb, Subgroup.card_bot] at hPc
    omega
  · rw [ht, Subgroup.card_top, hQ] at hPc
    omega

theorem card_eq_168_of_simple {Q : Type*} [Group Q] [Finite Q] [IsSimpleGroup Q]
    (hnab : ∃ a b : Q, a * b ≠ b * a) (hd : Nat.card Q ∣ 168) (h3 : 3 ∣ Nat.card Q) :
    Nat.card Q = 168 := by
  have hle : Nat.card Q ≤ 168 := Nat.le_of_dvd (by norm_num) hd
  have hpos : 0 < Nat.card Q := Nat.card_pos
  have hsolv : Group.IsSolvable Q → False := by
    intro hs
    obtain ⟨a, b, hab⟩ := hnab
    exact hab ((IsSimpleGroup.comm_iff_isSolvable (G := Q)).mpr hs a b)
  have hcases : Nat.card Q = 3 ∨ Nat.card Q = 6 ∨ Nat.card Q = 12 ∨ Nat.card Q = 24 ∨
      Nat.card Q = 21 ∨ Nat.card Q = 42 ∨ Nat.card Q = 84 ∨ Nat.card Q = 168 := by
    obtain ⟨k, hk⟩ := h3
    have hk' : k ≤ 56 := by omega
    interval_cases k <;> simp_all
  have hs : ∀ a b : ℕ, Nat.card Q ∣ 2 ^ a * 3 ^ b → False := fun a b h =>
    hsolv (HardMathSupport.Dickson.I271.isSolvable_of_card_dvd_two_three h)
  rcases hcases with h | h | h | h | h | h | h | h
  · exact (hs 3 1 (by rw [h]; norm_num)).elim
  · exact (hs 3 1 (by rw [h]; norm_num)).elim
  · exact (hs 3 1 (by rw [h]; norm_num)).elim
  · exact (hs 3 1 (by rw [h]; norm_num)).elim
  · have := eq_one_of_simple_card_seven_mul (m := 3) (by omega) (by norm_num)
    omega
  · have := eq_one_of_simple_card_seven_mul (m := 6) (by omega) (by norm_num)
    omega
  · have := eq_one_of_simple_card_seven_mul (m := 12) (by omega) (by norm_num)
    omega
  · exact h

end CFSG.AGLEmbeddingD2.Wilson.Census424Rest
