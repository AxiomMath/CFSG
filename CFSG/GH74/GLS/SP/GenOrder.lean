module

public import Mathlib.GroupTheory.Subgroup.Simple
public import Mathlib.Algebra.Group.Subgroup.Finite
public import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Tactic.Group
import CFSG.Shared.Mathlib.SetTheory.Cardinal.Finite_5

public section

namespace CFSG.GH74.GLS.SP

open scoped Pointwise

theorem gen_of_order {G : Type*} [Group G] [Finite G] [IsSimpleGroup G] {G₀ A : Subgroup G}
    (hG₀ : G₀ ≠ ⊥) (hA : A ≤ Subgroup.normalizer (G₀ : Set G)) (hAG : G₀ ⊓ A = ⊥)
    (hcard : Nat.card G ≤ Nat.card G₀ * Nat.card A) : G₀ = ⊤ := by
  have h1 := inv_card_sup hA hAG
  have h2 : G₀ ⊔ A = ⊤ := by
    apply Subgroup.eq_top_of_card_eq
    exact le_antisymm (Subgroup.card_le_card_group _) (h1 ▸ hcard)
  have hN : Subgroup.normalizer (G₀ : Set G) = ⊤ := by
    rw [eq_top_iff, ← h2]
    exact sup_le Subgroup.le_normalizer hA
  have : G₀.Normal := Subgroup.normalizer_eq_top_iff.1 hN
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal G₀ with h | h
  · exact absurd h hG₀
  · exact h

end CFSG.GH74.GLS.SP
