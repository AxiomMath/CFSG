module

public import Mathlib.GroupTheory.Abelianization.Defs

/-!
# Supplementary lemmas for `Mathlib.GroupTheory.Abelianization.Defs`

Lemmas about notions from `Mathlib.GroupTheory.Abelianization.Defs` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem abelianization_of_surjective {group : Type*} [Group group] :
    Function.Surjective (Group.Abelianization.of (G := group)) :=
  QuotientGroup.mk'_surjective (commutator group)

section

open scoped commutatorElement
variable {H : Type*} [Group H]

end

section

open scoped commutatorElement
variable {P : Type*} [Group P]

set_option autoImplicit true in
set_option maxSynthPendingDepth 3 in
theorem exists_abelianizationOf_eq (g : Group.Abelianization P) : ∃ x : P, Group.Abelianization.of x = g :=
  ⟨Quotient.out g, Quotient.out_eq g⟩

end

end CFSG
