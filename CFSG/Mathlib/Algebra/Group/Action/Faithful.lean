module

public import Mathlib.Algebra.Group.Action.Faithful

/-!
# Supplementary lemmas for `Mathlib.Algebra.Group.Action.Faithful`

Lemmas about notions from `Mathlib.Algebra.Group.Action.Faithful` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

section

variable {G : Type*} {X : Type*} [Group G] [MulAction G X]

theorem faithfulSMul_of_equiv {Y : Type*} [MulAction G Y] [FaithfulSMul G X] (f : X ≃ Y)
    (hf : ∀ (g : G) (x : X), f (g • x) = g • f x) : FaithfulSMul G Y :=
  ⟨fun {g₁ g₂} hg => eq_of_smul_eq_smul fun x => f.injective (by rw [hf, hf, hg])⟩

end

end CFSG
