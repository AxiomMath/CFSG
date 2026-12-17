module

public import Init.Core
public import Init.Data.Int.Basic
public import Init.Data.Zero
public import Init.PropLemmas
public import Mathlib.GroupTheory.Perm.Sign

/-!
# `CFSG.centralizer_T_type_all`

A lemma about notions from `Mathlib.GroupTheory.Perm.Sign`, used in several places across the library and
slow to check, so it has a module of its own: only the modules that use it wait for it.
-/

public section

namespace CFSG

set_option synthInstance.maxSize 20000 in
set_option synthInstance.maxHeartbeats 1000000 in
theorem centralizer_T_type_all :
    ∀ a c : Equiv.Perm (Fin 5), a * a = 1 → c * c = 1 → a ≠ 1 → c ≠ 1 → a ≠ c →
      a * c = c * a → Equiv.Perm.sign a = 1 → Equiv.Perm.sign c = 1 →
      ∀ g : Equiv.Perm (Fin 5), g * a = a * g → g * c = c * g →
        g = 1 ∨ g = a ∨ g = c ∨ g = a * c := by
  decide +kernel

end CFSG
