module

public import CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8.Eight89KCoverPG

public section

namespace CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8.KInputs

theorem coverPG3_cases_of_bounds (h : ∀ k l, k < 2 → l < 3 → Finite (CoverPG 3 0 0 k l) ∧
      Nat.card (CoverPG 3 0 0 k l) ≤ if l = 0 then 1080 else 360) (k l : ℕ) (hk : k < 2)
    (hl : l < 3) :
    Finite (CoverPG 3 0 0 k l) ∧ (Nat.card (CoverPG 3 0 0 k l) < 1080 ∨
      (Nat.card (CoverPG 3 0 0 k l) ≤ 1080 ∧ ((k = 1 ∧ l = 0) ∨
        ∃ χ : CoverPG 3 0 0 k l →* Multiplicative (ZMod 6), χ ≠ 1))) := by
  obtain ⟨hf, hc⟩ := h k l hk hl
  refine ⟨hf, ?_⟩
  rcases Nat.eq_zero_or_pos l with rfl | hl0
  · rw [ite_eq_left rfl] at hc
    interval_cases k
    · exact Or.inr ⟨hc, Or.inr (k91c3_hom ![Multiplicative.ofAdd 0, Multiplicative.ofAdd 0,
        Multiplicative.ofAdd 2] (by decide) 2 (by decide))⟩
    · exact Or.inr ⟨hc, Or.inl ⟨rfl, rfl⟩⟩
  · rw [ite_eq_right hl0.ne'] at hc
    exact Or.inl (by omega)

end CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8.KInputs
