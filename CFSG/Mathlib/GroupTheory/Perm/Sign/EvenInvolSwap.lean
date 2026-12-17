module

public import Init.Core
public import Init.Data.Int.Basic
public import Init.Data.Nat.Lemmas
public import Init.Data.Zero
public import Init.PropLemmas
public import Mathlib.GroupTheory.Perm.Sign

/-!
# `CFSG.even_invol_swap`

A lemma about notions from `Mathlib.GroupTheory.Perm.Sign`, used in several places across the library and
slow to check, so it has a module of its own: only the modules that use it wait for it.
-/

public section

namespace CFSG

set_option maxRecDepth 100000 in
theorem even_invol_swap :  ∀ (p q : Fin 6) (σ : Equiv.Perm (Fin 6)), p ≠ q → σ.sign = 1 →
    σ * σ = 1 → σ p = q → ∃ a b : Fin 6, a ≠ b ∧ Equiv.swap p q * σ = Equiv.swap a b  := by
  decide +kernel

end CFSG
