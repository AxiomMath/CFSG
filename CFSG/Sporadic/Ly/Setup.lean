module

public import CFSG.Blueprint.MatrixSeedIdentification
public import CFSG.Certificates.SchreierStabilizerGenerators
public import CFSG.Sporadic.Schreier.LyCheckOrbit
public import CFSG.Blueprint.NativeSporadic
import all CFSG.Blueprint.NativeSporadic
public import CFSG.Sporadic.Ly.KeySpec

public section

namespace CFSG.Sporadic.Ly

open Native Matrix
open CFSG.Sporadic.He.Native (toMat toMat_mulM toMat_idM toMat_powM toMat_rowsOf toMat_eq_of_beq
  mulM powM idM)

noncomputable abbrev mA : Matrix (Fin 111) (Fin 111) (ZMod 5) :=
  Blueprint.NativeSporadic.decode 5 111 1 Blueprint.NativeSporadic.LySeed1

noncomputable abbrev mB : Matrix (Fin 111) (Fin 111) (ZMod 5) :=
  Blueprint.NativeSporadic.decode 5 111 1 Blueprint.NativeSporadic.LySeed2

noncomputable abbrev mF : Matrix (Fin 111) (Fin 111) (ZMod 5) := toMat 5 111 formF

private theorem seedA_eq' : seedA = Blueprint.NativeSporadic.LySeed1 := rfl

private theorem seedB_eq' : seedB = Blueprint.NativeSporadic.LySeed2 := rfl

theorem toMat_matA : toMat 5 111 matA = mA := by
  unfold matA; rw [toMat_rowsOf, seedA_eq']

theorem toMat_matB : toMat 5 111 matB = mB := by
  unfold matB; rw [toMat_rowsOf, seedB_eq']

noncomputable abbrev mX : Matrix (Fin 111) (Fin 111) (ZMod 5) :=
  mA * ((mB * mA) * (mB * mA)) * mB * ((mA * mB ^ 4) * (mA * mB ^ 4))

theorem toMat_matX : toMat 5 111 matX = mX := by
  unfold matX matG matGi
  simp only [toMat_mulM, toMat_powM, toMat_matA, toMat_matB]

end CFSG.Sporadic.Ly

namespace CFSG.Sporadic.LySchreier

@[expose] def lyF : Matrix (Fin 111) (Fin 111) (ZMod 5) :=
  CFSG.Sporadic.He.Native.toMat 5 111 Native.bpForm

end CFSG.Sporadic.LySchreier

namespace CFSG.Sporadic.Ly

open Native Matrix
open CFSG.Sporadic.He.Native (toMat)
open CFSG.Sporadic.LySchreier (lyF)

class LySeed : Prop where
  mA_sq : mA * mA = 1
  mB_pow : mB ^ 5 = 1
  mX_pow : mX ^ 67 = 1
  form_A : mAᵀ * lyF * mA = lyF
  form_B : mBᵀ * lyF * mB = lyF

theorem mA_sq (hLySeed : LySeed) : mA * mA = 1 := hLySeed.mA_sq

theorem mB_pow (hLySeed : LySeed) : mB ^ 5 = 1 := hLySeed.mB_pow

theorem mX_pow (hLySeed : LySeed) : mX ^ 67 = 1 := hLySeed.mX_pow

theorem form_A (hLySeed : LySeed) : mAᵀ * lyF * mA = lyF := hLySeed.form_A

theorem form_B (hLySeed : LySeed) : mBᵀ * lyF * mB = lyF := hLySeed.form_B

theorem det_mB (hLySeed : LySeed) : mB.det = 1 := by
  have h := congrArg Matrix.det (mB_pow hLySeed)
  rwa [Matrix.det_pow, Matrix.det_one, ZMod.pow_card] at h

theorem det_mA (hLySeed : LySeed) : mA.det = 1 := by
  have h2 : mA.det * mA.det = 1 := by
    have := congrArg Matrix.det (mA_sq hLySeed)
    rwa [Matrix.det_mul, Matrix.det_one] at this
  have hX : mX.det = mA.det ^ 5 := by
    simp only [mX, Matrix.det_mul, Matrix.det_pow, det_mB hLySeed, one_pow, mul_one]
    ring
  have h67 : mX.det ^ 67 = 1 := by rw [← Matrix.det_pow, mX_pow hLySeed, Matrix.det_one]
  calc mA.det = (mA.det * mA.det) ^ 167 * mA.det := by rw [h2, one_pow, one_mul]
    _ = (mA.det ^ 5) ^ 67 := by ring
    _ = 1 := by rw [← hX, h67]

theorem det_mA_ne_zero
    (hLySeed : LySeed) : mA.det ≠ 0 := by rw [det_mA hLySeed]; exact one_ne_zero

theorem det_mB_ne_zero
    (hLySeed : LySeed) : mB.det ≠ 0 := by rw [det_mB hLySeed]; exact one_ne_zero

noncomputable abbrev gA (hLySeed : LySeed) : GL (Fin 111) (ZMod 5) :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero mA (det_mA_ne_zero hLySeed)

noncomputable abbrev gB (hLySeed : LySeed) : GL (Fin 111) (ZMod 5) :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero mB (det_mB_ne_zero hLySeed)

noncomputable abbrev J
    (hLySeed : LySeed) : Subgroup (GL (Fin 111) (ZMod 5)) :=
  Subgroup.closure {gA hLySeed, gB hLySeed}

@[expose] noncomputable def a
    (hLySeed : LySeed) : J hLySeed := ⟨gA hLySeed, Subgroup.subset_closure (Set.mem_insert _ _)⟩

@[expose] noncomputable def b
    (hLySeed : LySeed) : J hLySeed :=
  ⟨gB hLySeed, Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)⟩

noncomputable abbrev mat (hLySeed : LySeed)
    (g : J hLySeed) : Matrix (Fin 111) (Fin 111) (ZMod 5) :=
  ((g : GL (Fin 111) (ZMod 5)) : Matrix (Fin 111) (Fin 111) (ZMod 5))

theorem mat_mul (hLySeed : LySeed) (g h : J hLySeed) :
    mat hLySeed (g * h) = mat hLySeed g * mat hLySeed h := rfl

theorem mat_one (hLySeed : LySeed) : mat hLySeed (1 : J hLySeed) = 1 := rfl

theorem mat_injective (hLySeed : LySeed) : Function.Injective (mat hLySeed) := by
  intro g h e
  exact Subtype.ext (Units.ext e)

theorem mat_a (hLySeed : LySeed) : mat hLySeed (a hLySeed) = mA := rfl

theorem mat_b (hLySeed : LySeed) : mat hLySeed (b hLySeed) = mB := rfl

theorem closure_ab (hLySeed : LySeed) :
    Subgroup.closure ({a hLySeed, b hLySeed} : Set (J hLySeed)) = ⊤ := by
  have h := Subgroup.closure_preimage_eq_top
    ({gA hLySeed, gB hLySeed} : Set (GL (Fin 111) (ZMod 5)))
  convert h using 2
  ext x
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_preimage, Subgroup.coe_subtype]
  constructor
  · rintro (rfl | rfl) <;> simp [a, b]
  · rintro (h | h)
    · left; exact Subtype.ext h
    · right; exact Subtype.ext h

noncomputable def lyEquivJ (hLySeed : LySeed) : Blueprint.NativeSporadic.Ly ≃* J hLySeed :=
  Blueprint.NativeSporadic.matrixSeedEquiv 5 111 (by norm_num) mA mB (det_mA_ne_zero hLySeed)
    (det_mB_ne_zero hLySeed)

theorem det_and_form (hLySeed : LySeed)
    (g : J hLySeed) :
    (mat hLySeed g).det = 1 ∧ (mat hLySeed g)ᵀ * lyF * mat hLySeed g = lyF := by
  have hg : g ∈ Subgroup.closure ({a hLySeed, b hLySeed} : Set (J hLySeed)) := by
    rw [closure_ab hLySeed]; trivial
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · exact ⟨det_mA hLySeed, form_A hLySeed⟩
    · exact ⟨det_mB hLySeed, form_B hLySeed⟩
  | one => simp [mat_one hLySeed]
  | mul x y _ _ hx hy =>
    refine ⟨by rw [mat_mul hLySeed, Matrix.det_mul, hx.1, hy.1, mul_one], ?_⟩
    rw [mat_mul hLySeed, Matrix.transpose_mul]
    calc (mat hLySeed y)ᵀ * (mat hLySeed x)ᵀ * lyF * (mat hLySeed x * mat hLySeed y) =
          (mat hLySeed y)ᵀ * ((mat hLySeed x)ᵀ * lyF * mat hLySeed x) * mat hLySeed y := by
            simp only [Matrix.mul_assoc]
      _ = lyF := by rw [hx.2, hy.2]
  | inv x _ hx =>
    have hinv : mat hLySeed x⁻¹ * mat hLySeed x = 1 := by
      rw [← mat_mul hLySeed, inv_mul_cancel, mat_one hLySeed]
    have hinv' : mat hLySeed x * mat hLySeed x⁻¹ = 1 := by
      rw [← mat_mul hLySeed, mul_inv_cancel, mat_one hLySeed]
    refine ⟨?_, ?_⟩
    · have := congrArg Matrix.det hinv
      rw [Matrix.det_mul, hx.1, mul_one, Matrix.det_one] at this
      exact this
    · calc (mat hLySeed x⁻¹)ᵀ * lyF * mat hLySeed x⁻¹ =
            (mat hLySeed x⁻¹)ᵀ * ((mat hLySeed x)ᵀ * lyF * mat hLySeed x) *
              mat hLySeed x⁻¹ := by rw [hx.2]
        _ = (mat hLySeed x * mat hLySeed x⁻¹)ᵀ * lyF *
              (mat hLySeed x * mat hLySeed x⁻¹) := by
            rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
        _ = lyF := by rw [hinv', Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]

end CFSG.Sporadic.Ly

end

namespace CFSG.Sporadic.LySchreier
open CFSG.Sporadic.Ly
open Matrix

public theorem mat_pow' (hseed : LySeed) (g : J hseed) (n : ℕ) :
    mat hseed (g ^ n) = (mat hseed g) ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, mat_one hseed]
  | succ n ih => rw [pow_succ, pow_succ, mat_mul hseed, ih]

end CFSG.Sporadic.LySchreier

namespace CFSG.Sporadic.LySchreier
open CFSG.Sporadic.Ly
open Matrix

public theorem a_inv' (hseed : LySeed) : (a hseed)⁻¹ = a hseed := by
  rw [inv_eq_iff_mul_eq_one]
  apply mat_injective hseed
  rw [mat_mul hseed, mat_one hseed, mat_a hseed, mA_sq hseed]

end CFSG.Sporadic.LySchreier
