module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Transvection.Basic
public import Init.Core
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.SimpLemmas
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.LinearAlgebra.Projectivization.Cardinality

/-!
# Supplementary lemmas for `Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion`

Lemmas about notions from `Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

section

open Module
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]

omit [FiniteDimensional (ZMod 2) V] in
theorem transvection_mul_self {f : Dual (ZMod 2) V} {e₁ : V} (hf : f e₁ = 0) :
    LinearEquiv.transvection hf * LinearEquiv.transvection hf = 1 := by
  ext v
  rw [mul_apply_eq_comp, LinearEquiv.transvection.apply, LinearEquiv.transvection.apply,
    map_add, map_smul, hf, smul_eq_mul, mul_zero, add_zero, add_assoc, ZModModule.add_self,
    add_zero]
  rfl

end

section

theorem projective_line_three_card :
    Nat.card (Projectivization (ZMod 3) (Fin 2 → ZMod 3)) = 4 := by
  rw [Projectivization.card_of_finrank_two (ZMod 3) (Fin 2 → ZMod 3)
    (by simp [Module.finrank_fintype_fun_eq_card])]
  simp

section

open Module
variable {W : Type} [AddCommGroup W] [Module (ZMod 2) W]

theorem transvection_congr {f f' : Dual (ZMod 2) W} {d d' : W} (hf : f = f') (hd : d = d')
    (h : f d = 0) (h' : f' d' = 0) :
    LinearEquiv.transvection h = LinearEquiv.transvection h' := by
  subst hf
  subst hd
  rfl

end

end

end CFSG
