module

public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Basic.Finite.Defs

/-!
# Supplementary lemmas for `Mathlib.Algebra.Group.TypeTags.Basic`

Lemmas about notions from `Mathlib.Algebra.Group.TypeTags.Basic` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem burnsideB4h_two_smul {V : Type} [CommGroup V] (hV : ∀ v : V, v ^ 2 = 1) :
    ∀ x : Additive V, (2 : ℕ) • x = 0 := by
  intro x
  rw [← ofMul_toMul x, ← ofMul_pow, hV]
  rfl

section

variable {A : Type*} [CommGroup A]

theorem two_nsmul_additive (hexp : ∀ x : A, x * x = 1) (x : Additive A) :
    (2 : ℕ) • x = 0 := by
  rw [two_nsmul]
  exact hexp (Additive.toMul x)

end

section

variable {M : Type} [CommGroup M] [Finite M]

omit [Finite M] in
theorem burnsideB49_additive_exp2 (hw2 : ∀ m : M, m ^ 2 = 1) (v : Additive M) : v + v = 0 := by
  apply Additive.toMul.injective
  rw [toMul_add, toMul_zero, ← pow_two]
  exact hw2 (Additive.toMul v)

end

section

lemma qtwoDB19_ofMul_toMul {α : Type*} [Mul α] (s : Additive α) :
    Additive.ofMul (Additive.toMul s) = s := rfl

end

end CFSG
