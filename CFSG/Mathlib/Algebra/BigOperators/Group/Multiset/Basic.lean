module

public import Mathlib.Algebra.Order.BigOperators.Group.Multiset
public import Mathlib.Algebra.Order.Group.Nat

/-!
# Supplementary lemmas for `Mathlib.Algebra.BigOperators.Group.Multiset.Basic`

Lemmas about notions from `Mathlib.Algebra.BigOperators.Group.Multiset.Basic` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem add_le_sum_of_ne {s : Multiset ℕ} {a b : ℕ} (ha : a ∈ s) (hb : b ∈ s)
    (hab : a ≠ b) : a + b ≤ s.sum := by
  obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem ha
  rw [Multiset.sum_cons]
  have hbt : b ∈ t := (Multiset.mem_cons.mp hb).resolve_left fun h => hab h.symm
  have := Multiset.le_sum_of_mem hbt
  omega

end CFSG
