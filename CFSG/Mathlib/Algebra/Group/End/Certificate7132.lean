module

public import Init.Data.Fin.Basic
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.PropLemmas
public import Mathlib.Data.Fintype.Perm

/-!
# `CFSG.certificate7132`

A lemma about notions from `Mathlib.Algebra.Group.End`, used in several places across the library and
slow to check, so it has a module of its own: only the modules that use it wait for it.
-/

public section

namespace CFSG

open Equiv Equiv.Perm Equiv Equiv.Perm in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem certificate7132 :
    ∀ σ : Perm (Fin 7),
      σ * (swap 0 1 * swap 1 2 * swap 2 3 * swap 4 5) =
          (swap 0 1 * swap 1 2 * swap 2 3 * swap 4 5) * σ →
        σ * (swap 0 1 * swap 2 3) = (swap 0 1 * swap 2 3) * σ →
          σ = 1 ∨ σ = swap 0 2 * swap 1 3 ∨ σ = swap 4 5 ∨
            σ = swap 0 2 * swap 1 3 * swap 4 5 := by
  decide +kernel

end CFSG
