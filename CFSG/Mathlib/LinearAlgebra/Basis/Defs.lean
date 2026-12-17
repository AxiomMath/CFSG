module

public import Init.Core
public import Init.Data.Zero
public import Mathlib.LinearAlgebra.Basis.Defs

/-!
# Supplementary lemmas for `Mathlib.LinearAlgebra.Basis.Defs`

Lemmas about notions from `Mathlib.LinearAlgebra.Basis.Defs` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

section

variable {E : Type*} {M : Type*} [Field E] [AddCommGroup M] [Module E M] {ι : Type*} [DecidableEq ι] (b : Module.Basis ι E M) {i : ι}

omit [DecidableEq ι] in
theorem coord_self' (i : ι) : b.coord i (b i) = 1 := by
  rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same]

end

section

variable {E : Type*} {M : Type*} [Field E] [AddCommGroup M] [Module E M] {ι : Type*} [DecidableEq ι] (b : Module.Basis ι E M) {i : ι} {j : ι}

theorem coord_ne (hij : i ≠ j) : b.coord j (b i) = 0 := by
  rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply, ite_eq_right hij.symm]

end

end CFSG
