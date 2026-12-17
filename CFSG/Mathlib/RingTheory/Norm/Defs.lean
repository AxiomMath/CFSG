module

public import Init.Core
public import Mathlib.RingTheory.Norm.Defs

/-!
# Supplementary lemmas for `Mathlib.RingTheory.Norm.Defs`

Lemmas about notions from `Mathlib.RingTheory.Norm.Defs` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

lemma triD4Line_det_inv_norm (k K : Type) [Field k] [Field K] [Algebra k K]
    (g : GL (Fin 3) k) (c : Kˣ)
    (h : Matrix.GeneralLinearGroup.det g = Units.map (Algebra.norm k (S := K)) c) :
    Matrix.GeneralLinearGroup.det g⁻¹ = Units.map (Algebra.norm k (S := K)) c⁻¹ := by
  rw [map_inv, map_inv, h]

lemma triD4Line_det_mul (k K : Type) [Field k] [Field K] [Algebra k K]
    (g g' : GL (Fin 3) k) (c c' : Kˣ)
    (h : Matrix.GeneralLinearGroup.det g = Units.map (Algebra.norm k (S := K)) c)
    (h' : Matrix.GeneralLinearGroup.det g' = Units.map (Algebra.norm k (S := K)) c') :
    Matrix.GeneralLinearGroup.det (g * g') =
      Units.map (Algebra.norm k (S := K)) (c * c') := by
  rw [map_mul, map_mul, h, h']

end CFSG
