module

public import Init.Core
public import Init.Data.Fin.Basic
public import Init.Data.Nat.Basic
public import Init.Data.Nat.Lemmas
public import Init.Data.Zero
public import Mathlib.Data.Fintype.Perm

/-!
# `CFSG.perm_five_conj_three`

A lemma about notions from `Mathlib.Algebra.Group.End`, used in several places across the library and
slow to check, so it has a module of its own: only the modules that use it wait for it.
-/

public section

namespace CFSG

open Equiv in
theorem perm_five_conj_three : ∀ a b c d e f : Fin 5,
    (a ≠ b ∧ c ≠ d ∧ e ≠ f ∧ (swap a b * swap c d) ^ 3 = 1 ∧ swap a b * swap c d ≠ 1 ∧
    (swap c d * swap e f) ^ 3 = 1 ∧ swap c d * swap e f ≠ 1 ∧
    (swap a b * swap e f) ^ 2 = 1 ∧ swap a b * swap e f ≠ 1) →
      ∃ π : Perm (Fin 5), π * swap 0 1 * π⁻¹ = swap a b ∧ π * swap 1 2 * π⁻¹ = swap c d ∧
        π * swap 2 3 * π⁻¹ = swap e f := by
  decide +kernel

end CFSG
