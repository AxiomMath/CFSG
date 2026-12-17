module

public import Mathlib.Logic.Equiv.Fin.Basic
public import Init.Core
public import Init.Data.Fin.Basic
public import Init.Data.Nat.Basic

/-!
# Supplementary lemmas for `Mathlib.Logic.Equiv.Fin.Basic`

Lemmas about notions from `Mathlib.Logic.Equiv.Fin.Basic` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem finSumFinEquiv_symm_one : (finSumFinEquiv.symm (1 : Fin 4) : Fin 2 ⊕ Fin 2) = Sum.inl 1 := by decide

theorem finSumFinEquiv_symm_three : (finSumFinEquiv.symm (3 : Fin 4) : Fin 2 ⊕ Fin 2) = Sum.inr 1 := by decide

theorem finSumFinEquiv_symm_two : (finSumFinEquiv.symm (2 : Fin 4) : Fin 2 ⊕ Fin 2) = Sum.inr 0 := by decide

theorem finSumFinEquiv_symm_zero : (finSumFinEquiv.symm (0 : Fin 4) : Fin 2 ⊕ Fin 2) = Sum.inl 0 := by decide

section

theorem sp6ToSL_symm_six : (finSumFinEquiv.symm (6 : Fin 7) : Fin 6 ⊕ Fin 1) = Sum.inr 0 :=
  rfl

end

end CFSG
