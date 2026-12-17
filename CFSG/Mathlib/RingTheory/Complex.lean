module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.SimpleRing.Principal
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Option.Instances
public import Init.Data.Zero
public import Init.SimpLemmas
public import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# Supplementary lemmas for `Mathlib.RingTheory.Complex`

Lemmas about notions from `Mathlib.RingTheory.Complex` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem trace_idempotent_nat {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (P : Module.End ℂ V) (hP : IsIdempotentElem P) : ∃ m : ℕ, LinearMap.trace ℂ V P = m :=
  ⟨Module.finrank ℂ (LinearMap.range P), (LinearMap.IsIdempotentElem.isProj_range P hP).trace⟩

theorem trace_mul_of_finrank_eq_one {W : Type*} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] (h : Module.finrank ℂ W = 1) (f g : Module.End ℂ W) :
    LinearMap.trace ℂ W (f * g) = LinearMap.trace ℂ W f * LinearMap.trace ℂ W g := by
  let b := Module.finBasisOfFinrankEq ℂ W h
  rw [LinearMap.trace_eq_matrix_trace ℂ b, LinearMap.trace_eq_matrix_trace ℂ b,
    LinearMap.trace_eq_matrix_trace ℂ b, LinearMap.toMatrix_mul]
  simp [Matrix.trace_fin_one, Matrix.mul_apply]

section

universe v

lemma bilinForm_toMatrix_flip
    {ι : Type*} [Fintype ι] [DecidableEq ι] {W : Type*}
    [AddCommMonoid W] [Module ℂ W] (b : Module.Basis ι ℂ W)
    (B : LinearMap.BilinForm ℂ W) :
    LinearMap.BilinForm.toMatrix b
        (((LinearMap.BilinForm.flipHom :
            LinearMap.BilinForm ℂ W ≃ₗ[ℂ] LinearMap.BilinForm ℂ W).toLinearMap) B) =
      (LinearMap.BilinForm.toMatrix b B).transpose := by
  ext i j
  simp [LinearMap.BilinForm.flip_apply]

theorem trace_linearEquiv_eq_ncard_fixedPoints_of_permutes_basis
    {ι M : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup M] [Module ℂ M]
    (b : Module.Basis ι ℂ M)
    (σ : Equiv.Perm ι)
    (T : M ≃ₗ[ℂ] M)
    (hT : ∀ i, T (b i) = b (σ i)) :
    LinearMap.trace ℂ M T.toLinearMap =
      ((Function.fixedPoints σ).ncard : ℂ) := by
  classical
  have hmatrix :
      LinearMap.toMatrix b b T.toLinearMap = (σ⁻¹).permMatrix ℂ := by
    ext i j
    by_cases h : σ j = i
    · have hsymm : σ⁻¹ i = j := by
        rw [← h]
        simp
      simp [LinearMap.toMatrix_apply, hT, h, hsymm]
    · have hsymm : σ⁻¹ i ≠ j := by
        intro hsymm
        apply h
        rw [← hsymm]
        simp
      have hsymm' : (Equiv.symm σ) i ≠ j := by
        exact hsymm
      rw [LinearMap.toMatrix_apply]
      have hentry :
          (b.repr ((T : M →ₗ[ℂ] M) (b j))) i = (b.repr (b (σ j))) i := by
        simpa using congrArg (fun v => (b.repr v) i) (hT j)
      rw [hentry]
      simp [h, hsymm']
  calc
    LinearMap.trace ℂ M T.toLinearMap =
        Matrix.trace (LinearMap.toMatrix b b T.toLinearMap) := by
          rw [LinearMap.trace_eq_matrix_trace ℂ b T.toLinearMap]
    _ = Matrix.trace ((σ⁻¹).permMatrix ℂ) := by
          rw [hmatrix]
    _ = ((Function.fixedPoints (σ⁻¹ : Equiv.Perm ι)).ncard : ℂ) := by
          exact Matrix.trace_permutation (R := ℂ) (σ := σ⁻¹)
    _ = ((Function.fixedPoints σ).ncard : ℂ) := by
          congr 1
          congr 1
          ext i
          constructor
          · intro hi
            change σ⁻¹ i = i at hi
            calc
              σ i = σ (σ⁻¹ i) := by rw [hi]
              _ = i := by simp
          · intro hi
            change σ i = i at hi
            apply σ.injective
            simp [hi]

end

end CFSG
