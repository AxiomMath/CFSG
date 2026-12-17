module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.End

/-!
# Supplementary lemmas for `Mathlib.Dynamics.BirkhoffSum.Basic`

Lemmas about notions from `Mathlib.Dynamics.BirkhoffSum.Basic` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

section

variable {V : Type*} [CommGroup V] [Finite V]

omit [Finite V] in
theorem prod_pow_apply_fixed {e : MulAut V} {n : ℕ} (he : e ^ n = 1) (u : V) :
    e (∏ k ∈ Finset.range n, (e ^ k) u) = ∏ k ∈ Finset.range n, (e ^ k) u := by
  rw [map_prod]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have h1 : ∀ k, e ((e ^ k) u) = (e ^ (k + 1)) u := fun k => by
      rw [pow_succ', MulAut.mul_apply]
    simp_rw [h1]
    rw [Finset.prod_range_succ, Finset.prod_range_succ' (fun k => (e ^ k) u), he, pow_zero]

end

end CFSG
