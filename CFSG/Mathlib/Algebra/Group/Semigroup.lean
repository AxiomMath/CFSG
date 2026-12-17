module

public import Mathlib.Algebra.Group.Semigroup
public import Init.BinderNameHint
public import Init.Classical
public import Init.Core
public import Init.SimpLemmas
public import Mathlib.Algebra.Group.Commute.Defs
public import Mathlib.Tactic.Push
import Batteries.Tactic.Init

/-!
# Supplementary lemmas for `Mathlib.Algebra.Group.Semigroup`

Lemmas about notions from `Mathlib.Algebra.Group.Semigroup` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem commute_of_mul_eq {M : Type*} [Mul M] {a b : M} (h : a * b = b * a) : Commute a b := h

section

lemma exists_mul_ne_of_not_isMulCommutative {H : Type*} [Mul H]
    (h : ¬ IsMulCommutative H) : ∃ a b : H, a * b ≠ b * a := by
  by_contra hcon
  push Not at hcon
  exact h (isMulCommutative_iff.mpr hcon)

theorem mul_self_of_comm {M : Type} [Semigroup M] {x y : M} (hxy : x * y = y * x) :
    (x * y) * (x * y) = (x * x) * (y * y) :=
  Commute.mul_mul_mul_comm hxy.symm x y

end

end CFSG
