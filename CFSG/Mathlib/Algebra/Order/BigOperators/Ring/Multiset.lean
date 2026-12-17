module

public import Init.Core
public import Init.Data.Bool
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.List.Basic
public import Init.Data.List.Lemmas
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.SimpLemmas
public import Mathlib.Algebra.BigOperators.Group.List.Defs
public import Mathlib.Algebra.GroupWithZero.Nat
public import Mathlib.Data.Multiset.Defs

/-!
# Supplementary lemmas for `Mathlib.Algebra.Order.BigOperators.Ring.Multiset`

Lemmas about notions from `Mathlib.Algebra.Order.BigOperators.Ring.Multiset` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem ggK1Dm_exists_tail {H : ℕ} {l : List ℕ} (hlen : l.length ≤ H)
    (hpos : ∀ j ∈ l, j ≠ 0) :
    ∃ tail : List ℕ, tail.length = H ∧ tail.sum = l.sum ∧
      Multiset.ofList (tail.filter (fun j => decide (j ≠ 0))) = (l : Multiset ℕ) := by
  refine ⟨l ++ List.replicate (H - l.length) 0, ?_, ?_, ?_⟩
  · rw [List.length_append, List.length_replicate]; omega
  · rw [List.sum_append, List.sum_replicate]; simp
  · have hfl : l.filter (fun j => decide (j ≠ 0)) = l :=
      List.filter_eq_self.mpr (fun a ha => by simp [hpos a ha])
    rw [List.filter_append, List.filter_replicate, hfl]
    simp

end CFSG
