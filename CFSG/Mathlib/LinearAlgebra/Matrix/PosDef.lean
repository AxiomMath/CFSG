module

public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Init.Data.Fin.Basic
public import Mathlib.Algebra.Order.Ring.Star

/-!
# Supplementary lemmas for `Mathlib.LinearAlgebra.Matrix.PosDef`

Lemmas about notions from `Mathlib.LinearAlgebra.Matrix.PosDef` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

section

open Subgroup Module
variable {K : Type} {V : Type} [Field K] [Finite K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

omit [Finite K] [FiniteDimensional K V] in
theorem omega_polarBilin_comp_nondeg {Q : QuadraticForm K V} {W : Submodule K V}
    (h : (LinearMap.BilinForm.restrict Q.polarBilin W).Nondegenerate) :
    (Q.comp W.subtype).polarBilin.Nondegenerate := by
  have heq : (Q.comp W.subtype).polarBilin = LinearMap.BilinForm.restrict Q.polarBilin W := by
    rw [QuadraticMap.polarBilin_comp]
    ext x y
    rfl
  rw [heq]
  exact h

end

section

lemma castLE_castSucc_castSucc (i : Fin 6) :
    Fin.castLE (by norm_num : 6 ≤ 8) i = Fin.castSucc (Fin.castSucc i) := rfl

end

end CFSG
