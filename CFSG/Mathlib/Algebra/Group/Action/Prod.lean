module

public import Mathlib.Algebra.Group.Action.Faithful
public import Mathlib.Algebra.Group.Equiv.Defs

/-!
# Supplementary lemmas for `Mathlib.Algebra.Group.Action.Prod`

Lemmas about notions from `Mathlib.Algebra.Group.Action.Prod` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

section

variable {G : Type*} {X : Type*} [Group G] [MulAction G X]

theorem faithfulSMul_of_mulEquiv {H : Type*} [Group H] [MulAction H X] [FaithfulSMul H X]
    (e : H ≃* G) (he : ∀ (g : G) (x : X), g • x = e.symm g • x) : FaithfulSMul G X :=
  ⟨fun {g₁ g₂} hg => e.symm.injective (eq_of_smul_eq_smul fun x => by rw [← he, ← he, hg])⟩

end

end CFSG
