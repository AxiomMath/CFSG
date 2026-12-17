module

public import Init.Core
public import Mathlib.Order.Preorder.Finite

/-!
# Supplementary lemmas for `Mathlib.Basic.Countable.Defs`

Lemmas about notions from `Mathlib.Basic.Countable.Defs` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem exists_covBy_of_lt_of_le {α : Type*} [PartialOrder α] [Finite α] {x y : α}
    (h : x < y) : ∃ z : α, x ⋖ z ∧ z ≤ y := by
  have hfin : (Set.Ioc x y).Finite := Set.toFinite _
  obtain ⟨z, hz, hmin⟩ := Set.Finite.exists_minimal hfin ⟨y, h, le_rfl⟩
  rw [Set.mem_Ioc] at hz
  refine ⟨z, ⟨hz.1, ?_⟩, hz.2⟩
  intro c hxc hcz
  have hcy : c ≤ y := le_of_lt (lt_of_lt_of_le hcz hz.2)
  have hcs : c ∈ Set.Ioc x y := ⟨hxc, hcy⟩
  exact not_le_of_gt hcz (hmin hcs (le_of_lt hcz))

end CFSG
