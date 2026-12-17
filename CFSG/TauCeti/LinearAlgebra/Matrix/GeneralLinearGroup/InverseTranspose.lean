module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InverseTranspose

/-!
# Supplementary lemmas for `TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InverseTranspose`

Lemmas about notions from `TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InverseTranspose` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem burnsideA315h_det_invT {F : Type} [Field F] (g : GL (Fin 3) F) :
    Matrix.GeneralLinearGroup.det (Matrix.GeneralLinearGroup.inverseTranspose g) =
      (Matrix.GeneralLinearGroup.det g)⁻¹ := by
  apply Units.ext
  simp [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_transpose]

theorem ka_outc_det_inverseTranspose {F : Type} [Field F] (A : GL (Fin 4) F) :
    Matrix.GeneralLinearGroup.det (Matrix.GeneralLinearGroup.inverseTranspose A) =
      (Matrix.GeneralLinearGroup.det A)⁻¹ := by
  apply Units.ext
  rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.GeneralLinearGroup.coe_inverseTranspose,
    Matrix.det_transpose, ← Matrix.GeneralLinearGroup.val_det_apply, map_inv]

section

open Matrix
variable {K : Type} [Field K] {n : ℕ}

theorem det_inverseTranspose (B : GL (Fin n) K) :
    GeneralLinearGroup.det (GeneralLinearGroup.inverseTranspose B) =
      (GeneralLinearGroup.det B)⁻¹ := by
  refine Units.ext ?_
  rw [GeneralLinearGroup.val_det_apply, GeneralLinearGroup.coe_inverseTranspose, det_transpose,
    ← GeneralLinearGroup.val_det_apply, map_inv]

end

section

open scoped commutatorElement
open Matrix
variable {n : ℕ} {K : Type} [Field K]

theorem det_inverseTranspose_psl (A : GL (Fin n) K) :
    GeneralLinearGroup.det (GeneralLinearGroup.inverseTranspose A) =
      (GeneralLinearGroup.det A)⁻¹ := by
  refine Units.ext ?_
  rw [GeneralLinearGroup.val_det_apply, GeneralLinearGroup.coe_inverseTranspose, det_transpose,
    ← GeneralLinearGroup.val_det_apply, map_inv]

end

end CFSG
