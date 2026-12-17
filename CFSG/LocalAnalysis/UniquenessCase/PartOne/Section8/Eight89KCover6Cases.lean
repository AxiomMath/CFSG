module

public import CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8.Eight89KCoverPG

public section

namespace CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8.KInputs

theorem coverPG6_cases_of_bounds (h : ∀ i j k l, i < 2 → j < 2 → k < 2 → l < 3 →
      Finite (CoverPG 6 i j k l) ∧
        Nat.card (CoverPG 6 i j k l) ≤ (if i = j then 2160 else 1080) / (if l = 0 then 1 else 3))
    (i j k l : ℕ) (hi : i < 2) (hj : j < 2) (hk : k < 2) (hl : l < 3) :
    Finite (CoverPG 6 i j k l) ∧ (Nat.card (CoverPG 6 i j k l) < 2160 ∨
      (Nat.card (CoverPG 6 i j k l) ≤ 2160 ∧ ((i = 1 ∧ j = 1 ∧ k = 1 ∧ l = 0) ∨
        ∃ χ : CoverPG 6 i j k l →* Multiplicative (ZMod 6), χ ≠ 1))) := by
  obtain ⟨hf, hN⟩ := h i j k l hi hj hk hl
  refine ⟨hf, ?_⟩
  by_cases hbig : i = j ∧ l = 0
  · obtain ⟨rfl, rfl⟩ := hbig
    rw [ite_eq_left rfl, ite_eq_left rfl, Nat.div_one] at hN
    interval_cases i <;> interval_cases k
    · exact Or.inr ⟨hN, Or.inr (k91c3_hom ![Multiplicative.ofAdd 0, Multiplicative.ofAdd 0,
        Multiplicative.ofAdd 1] (by decide) 2 (by decide))⟩
    · exact Or.inr ⟨hN, Or.inr (k91c3_hom ![Multiplicative.ofAdd 0, Multiplicative.ofAdd 3,
        Multiplicative.ofAdd 3] (by decide) 2 (by decide))⟩
    · exact Or.inr ⟨hN, Or.inr (k91c3_hom ![Multiplicative.ofAdd 0, Multiplicative.ofAdd 0,
        Multiplicative.ofAdd 2] (by decide) 2 (by decide))⟩
    · exact Or.inr ⟨hN, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩
  · have hlt : (if i = j then 2160 else 1080) / (if l = 0 then 1 else 3) < 2160 := by
      by_cases h1 : i = j
      · rw [ite_eq_left h1, ite_eq_right fun h2 => hbig ⟨h1, h2⟩]
        norm_num
      · rw [ite_eq_right h1]
        split_ifs <;> norm_num
    exact Or.inl (lt_of_le_of_lt hN hlt)

end CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8.KInputs
