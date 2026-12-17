module

public import Init.Core
public import Init.Data.Fin.Basic
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.SimpLemmas
public import Mathlib.GroupTheory.Perm.Fin

/-!
# Supplementary lemmas for `Mathlib.GroupTheory.Perm.Fin`

Lemmas about notions from `Mathlib.GroupTheory.Perm.Fin` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

lemma decomposeFin_symm_zero_succ {n : ℕ} (τ : Equiv.Perm (Fin n)) (i : Fin n) :
    (Equiv.Perm.decomposeFin.symm (0, τ) : Equiv.Perm (Fin (n + 1))) i.succ = (τ i).succ := by
  rw [Equiv.Perm.decomposeFin_symm_apply_succ]
  simp

end CFSG
