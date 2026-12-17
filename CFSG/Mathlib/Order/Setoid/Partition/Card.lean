module

public import Init.Core
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Data.Set.Card

/-!
# Supplementary lemmas for `Mathlib.Order.Setoid.Partition.Card`

Lemmas about notions from `Mathlib.Order.Setoid.Partition.Card` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem finsum_mem_const_nsmul {α : Type*} {M : Type*} [AddCommMonoid M] {s : Set α}
    (hs : s.Finite) (c : M) : ∑ᶠ _ ∈ s, c = s.ncard • c := by
  rw [finsum_mem_eq_finite_toFinset_sum _ hs, Finset.sum_const, Set.ncard_eq_toFinset_card s hs]

end CFSG
