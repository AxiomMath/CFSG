module

public import Init.Core
public import Init.Data.Fin.Basic
public import Init.Data.Fin.Lemmas
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# Supplementary lemmas for `Mathlib.Data.Fin.Tuple.Basic`

Lemmas about notions from `Mathlib.Data.Fin.Tuple.Basic` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem g2of_covBy_cons {n : ℕ} {α : Type*} [LT α] {x : α} {Ws : Fin (n + 1) → α}
    (hxz : x ⋖ Ws 0) (hcov : ∀ i : Fin n, Ws i.castSucc ⋖ Ws i.succ) :
    ∀ i : Fin (n + 1), (Fin.cons (α := fun _ => α) x Ws) i.castSucc ⋖
      (Fin.cons (α := fun _ => α) x Ws) i.succ := by
  intro i
  induction i using Fin.cases with
  | zero =>
    simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ]
    exact hxz
  | succ j =>
    simp only [Fin.castSucc_succ, Fin.cons_succ]
    exact hcov j

end CFSG
