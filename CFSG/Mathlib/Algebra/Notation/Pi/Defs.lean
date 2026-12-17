module

public import Init.Core
public import Init.Data.Int.Basic
public import Init.Data.List.Basic
public import Init.Data.List.Lemmas
public import Init.Data.List.Nat.TakeDrop
public import Init.Data.List.OfFn
public import Init.GetElem
public import Init.SimpLemmas
public import Mathlib.Algebra.Notation.Pi.Defs
public import Mathlib.Data.Nat.Basic

/-!
# Supplementary lemmas for `Mathlib.Algebra.Notation.Pi.Defs`

Lemmas about notions from `Mathlib.Algebra.Notation.Pi.Defs` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem zipWith_add_ofFn {n : ℕ} (a b : Fin n → ℤ) :
    List.zipWith (· + ·) (List.ofFn a) (List.ofFn b) = List.ofFn (a + b) := by
  apply List.ext_getElem <;> simp

theorem zipWith_sub_ofFn' {n : ℕ} (a b : Fin n → ℤ) :
    List.zipWith (· - ·) (List.ofFn a) (List.ofFn b) = List.ofFn (a - b) := by
  apply List.ext_getElem <;> simp

end CFSG
