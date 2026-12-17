module

public import Mathlib.Algebra.Group.Prod
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
public import Init.Core
public import Init.Data.Nat.Basic

/-!
# Supplementary lemmas for `Mathlib.Algebra.Group.Equiv.TypeTags`

Lemmas about notions from `Mathlib.Algebra.Group.Equiv.TypeTags` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem isCyclic_prod_of_subsingleton {A B : Type*} [Group A] [Group B] [IsCyclic A]
    [Subsingleton B] : IsCyclic (A × B) := by
  have : Unique B := ⟨⟨1⟩, fun b => Subsingleton.elim _ _⟩
  exact isCyclic_of_surjective (MulEquiv.prodUnique (M := A) (N := B)).symm.toMonoidHom
    (MulEquiv.prodUnique (M := A) (N := B)).symm.surjective

section

lemma prod_fst_pow {M N : Type*} [Monoid M] [Monoid N] (x : M × N) (n : ℕ) :
    (x ^ n).1 = x.1 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, pow_succ, Prod.fst_mul, ih]

end

end CFSG
