module


/-!
# Supplementary lemmas for `Init.Data.Nat.Fold`

Lemmas about notions from `Init.Data.Nat.Fold` that are used in several places across the library,
stated and proved without Mathlib.
-/

public section

namespace CFSG

theorem nat_all_iff {n : Nat} {f : (i : Nat) → i < n → Bool} :
    Nat.all n f = true ↔ ∀ i (h : i < n), f i h = true := by
  rw [Nat.all_eq_finRange_all, List.all_eq_true]
  exact ⟨fun H i h => H ⟨i, h⟩ (List.mem_finRange _), fun H x _ => H x.1 x.2⟩

theorem nat_any_iff {n : Nat} {f : (i : Nat) → i < n → Bool} :
    Nat.any n f = true ↔ ∃ i, ∃ h : i < n, f i h = true := by
  rw [Nat.any_eq_finRange_any, List.any_eq_true]
  exact ⟨fun ⟨x, _, hx⟩ => ⟨x.1, x.2, hx⟩, fun ⟨i, h, hf⟩ => ⟨⟨i, h⟩, List.mem_finRange _, hf⟩⟩

end CFSG
