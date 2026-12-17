module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal

/-!
# Supplementary lemmas for `Mathlib.RingTheory.Polynomial.DegreeLT`

Lemmas about notions from `Mathlib.RingTheory.Polynomial.DegreeLT` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

section

open Matrix
variable {k : Type} [Field k]

theorem apply_self_ne_zero {D : GL (Fin 3) k}
    (hD : (D : Matrix (Fin 3) (Fin 3) k).IsUpperTriangular) (i : Fin 3) :
    (D : Matrix (Fin 3) (Fin 3) k) i i ≠ 0 := by
  intro h0
  have hdet := (GeneralLinearGroup.det D).ne_zero
  rw [GeneralLinearGroup.val_det_apply, Matrix.det_of_isUpperTriangular hD] at hdet
  exact hdet (Finset.prod_eq_zero (Finset.mem_univ i) h0)

end

end CFSG
