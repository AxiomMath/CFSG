module

public import CFSG.Timmesfeld.LieEmbed.UnitaryForms

public section

namespace CFSG.Timmesfeld.LieEmbed

open Matrix CFSG.LieType.Universal.Unitary

variable {F : Type*} [Field F] {σ : F ≃+* F} {n : ℕ}

theorem uRow_mulVec_vecMul_of_isometry {A : Matrix (Fin n) (Fin n) F}
    (hA : conjTr σ A * antidiag n * A = antidiag n) (v : Fin n → F) :
    uRow σ (A *ᵥ v) ᵥ* A = uRow σ v := by
  rw [conjTr] at hA
  rw [uRow, uRow, map_mulVec_sigma, vecMul_mulVec, vecMul_vecMul, hA]

theorem mul_uNil_of_isometry {A : Matrix (Fin n) (Fin n) F}
    (hA : conjTr σ A * antidiag n * A = antidiag n) (v : Fin n → F) :
    A * uNil σ v = uNil σ (A *ᵥ v) * A := by
  rw [uNil, uNil, mul_vecMulVec, vecMulVec_mul, uRow_mulVec_vecMul_of_isometry hA]

theorem mul_uTrans_of_isometry {A : Matrix (Fin n) (Fin n) F}
    (hA : conjTr σ A * antidiag n * A = antidiag n) (v : Fin n → F) (c : F) :
    A * uTrans σ v c = uTrans σ (A *ᵥ v) c * A := by
  rw [uTrans, uTrans, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, Matrix.add_mul,
    Matrix.one_mul, Matrix.smul_mul, mul_uNil_of_isometry hA]

theorem map_uTrans (φ : F ≃+* F) (hφ : ∀ c, φ (σ c) = σ (φ c)) (v : Fin n → F) (c : F) :
    (uTrans σ v c).map φ = uTrans σ (fun i => φ (v i)) (φ c) := by
  rw [uTrans, uTrans, Matrix.map_add _ (map_add φ), Matrix.map_one _ (map_zero φ) (map_one φ),
    Matrix.map_smul' _ _ _ (map_mul φ)]
  congr 2
  ext i j
  simp only [uNil, Matrix.map_apply, vecMulVec_apply, uRow_apply, map_mul, hφ]

end CFSG.Timmesfeld.LieEmbed

end

namespace CFSG.StandardType.ClassicalPosition
open CFSG.LieType.Universal
open CFSG.LieType.Universal.Unitary

public theorem gPSUr_pairGen_conj {F : Type} [Field F] {n : ℕ} (σ : F ≃+* F)
    (u : Unitary.SU σ n) (x y : Fin n → F) (c : F) :
    ((u : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) *
        (1 + c • Matrix.vecMulVec x
              (Matrix.vecMul (fun i => σ.toRingHom (y i)) (Unitary.antidiag n)) -
          σ.toRingHom c • Matrix.vecMulVec y
              (Matrix.vecMul (fun i => σ.toRingHom (x i)) (Unitary.antidiag n))) *
        ((((u : GL (Fin n) F))⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) =
      1 + c • Matrix.vecMulVec
            (Matrix.mulVec (((u : GL (Fin n) F) : Matrix (Fin n) (Fin n) F)) x)
            (Matrix.vecMul (fun i =>
              σ.toRingHom (Matrix.mulVec (((u : GL (Fin n) F) : Matrix (Fin n) (Fin n) F)) y i))
              (Unitary.antidiag n)) -
        σ.toRingHom c • Matrix.vecMulVec
            (Matrix.mulVec (((u : GL (Fin n) F) : Matrix (Fin n) (Fin n) F)) y)
            (Matrix.vecMul (fun i =>
              σ.toRingHom (Matrix.mulVec (((u : GL (Fin n) F) : Matrix (Fin n) (Fin n) F)) x i))
              (Unitary.antidiag n)) := by
  let U : Matrix (Fin n) (Fin n) F := ((u : GL (Fin n) F) : Matrix (Fin n) (Fin n) F)
  let V : Matrix (Fin n) (Fin n) F :=
    ((((u : GL (Fin n) F))⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F)
  change U * (1 + c • Matrix.vecMulVec x
            (Matrix.vecMul (fun i => σ.toRingHom (y i)) (Unitary.antidiag n)) -
        σ.toRingHom c • Matrix.vecMulVec y
            (Matrix.vecMul (fun i => σ.toRingHom (x i)) (Unitary.antidiag n))) * V =
      1 + c • Matrix.vecMulVec (Matrix.mulVec U x)
            (Matrix.vecMul (fun i => σ.toRingHom (Matrix.mulVec U y i)) (Unitary.antidiag n)) -
        σ.toRingHom c • Matrix.vecMulVec (Matrix.mulVec U y)
            (Matrix.vecMul (fun i => σ.toRingHom (Matrix.mulVec U x i)) (Unitary.antidiag n))
  have hUV : U * V = 1 := by
    change (((u : GL (Fin n) F)) : Matrix (Fin n) (Fin n) F) *
      ((((u : GL (Fin n) F))⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) = 1
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hiso : conjTr σ U * Unitary.antidiag n * U = Unitary.antidiag n := by
    have h := CFSG.Timmesfeld.LieEmbed.suMat_isometry σ u
    rwa [CFSG.Timmesfeld.LieEmbed.suMat_apply] at h
  have hrow : ∀ v : Fin n → F,
      Matrix.vecMul (Timmesfeld.LieEmbed.uRow σ v) V =
        Timmesfeld.LieEmbed.uRow σ (Matrix.mulVec U v) := by
    intro v
    have h := CFSG.Timmesfeld.LieEmbed.uRow_mulVec_vecMul_of_isometry hiso v
    rw [← h, Matrix.vecMul_vecMul, hUV, Matrix.vecMul_one]
  have hN1 : U * Matrix.vecMulVec x
        (Matrix.vecMul (fun i => σ.toRingHom (y i)) (Unitary.antidiag n)) * V =
      Matrix.vecMulVec (Matrix.mulVec U x)
        (Matrix.vecMul (fun i => σ.toRingHom (Matrix.mulVec U y i)) (Unitary.antidiag n)) := by
    rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul]
    rw [show Matrix.vecMul (fun i => σ.toRingHom (y i)) (Unitary.antidiag n) =
        Timmesfeld.LieEmbed.uRow σ y from rfl]
    rw [hrow y]
    rfl
  have hN2 : U * Matrix.vecMulVec y
        (Matrix.vecMul (fun i => σ.toRingHom (x i)) (Unitary.antidiag n)) * V =
      Matrix.vecMulVec (Matrix.mulVec U y)
        (Matrix.vecMul (fun i => σ.toRingHom (Matrix.mulVec U x i)) (Unitary.antidiag n)) := by
    rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul]
    rw [show Matrix.vecMul (fun i => σ.toRingHom (x i)) (Unitary.antidiag n) =
        Timmesfeld.LieEmbed.uRow σ x from rfl]
    rw [hrow x]
    rfl
  simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.add_mul,
    Matrix.sub_mul, Matrix.smul_mul, hUV, hN1, hN2]

end CFSG.StandardType.ClassicalPosition
