module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Pi
public import Init.Classical
public import Init.Core
public import Init.Data.Fin.Basic
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.SimpLemmas
public import Mathlib.LinearAlgebra.Center
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.RingTheory.TotallySplit

/-!
# Supplementary lemmas for `Mathlib.LinearAlgebra.Matrix.StdBasis`

Lemmas about notions from `Mathlib.LinearAlgebra.Matrix.StdBasis` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

section

open Matrix
variable {n : ℕ} {K : Type*} [Field K]

theorem dual_apply_eq_dot (f : Module.Dual K (Fin n → K)) (v : Fin n → K) :
    f v = (fun i => f (Pi.single i 1)) ⬝ᵥ v := by
  rw [LinearMap.pi_apply_eq_sum_univ f v, dotProduct, Finset.sum_congr rfl]
  intro i _
  rw [mul_comm, smul_eq_mul]
  congr 2
  funext j
  simp [Pi.single_apply, eq_comm]

end

section

lemma bmDPU_vecMulVec_eq_of_indep {F : Type} [Field F] {n : ℕ} {x y a b : Fin n → F}
    (hlin : LinearIndependent F ![x, y])
    (h : Matrix.vecMulVec x a = Matrix.vecMulVec y b) : a = 0 ∧ b = 0 := by
  have key : ∀ (p q : F), p • x + q • y = 0 → p = 0 ∧ q = 0 := by
    intro p q hpq
    have hg : (∑ i : Fin 2, (![p, q] : Fin 2 → F) i • ![x, y] i) = 0 := by
      simpa [Fin.sum_univ_two] using hpq
    have h0 := (Fintype.linearIndependent_iff.mp hlin) ![p, q] hg
    exact ⟨by simpa using h0 0, by simpa using h0 1⟩
  have hcol : ∀ j, a j • x = b j • y := by
    intro j
    funext i
    have hi := congrFun (congrFun h i) j
    simp only [Matrix.vecMulVec_apply] at hi
    simp only [Pi.smul_apply]
    calc a j * x i = x i * a j := mul_comm _ _
      _ = y i * b j := hi
      _ = b j * y i := mul_comm _ _
  have hzero : ∀ j, a j = 0 ∧ b j = 0 := by
    intro j
    have h1 : a j • x + (-(b j)) • y = 0 := by
      rw [neg_smul, ← sub_eq_add_neg, hcol j, sub_self]
    exact ⟨(key _ _ h1).1, neg_eq_zero.mp (key _ _ h1).2⟩
  exact ⟨funext fun j => (hzero j).1, funext fun j => (hzero j).2⟩

open Matrix in
lemma exists_indep_of_not_scalar {K : Type*} [Field K] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) K} (hA : ∀ d : K, A ≠ d • 1) :
    ∃ v : Fin n → K, LinearIndependent K ![v, A *ᵥ v] := by
  by_contra h
  push Not at h
  obtain ⟨a, ha⟩ := LinearMap.exists_eq_smul_id_of_forall_notLinearIndependent
    (f := A.mulVecLin) h
  apply hA a
  apply Matrix.ext_of_mulVec_single
  intro i
  have hx := DFunLike.congr_fun ha (Pi.single i 1)
  have hx' : A *ᵥ Pi.single i (1 : K) = a • Pi.single i 1 := by
    simpa [Matrix.mulVecLin_apply, Matrix.smul_mulVec, Matrix.one_mulVec] using hx
  rw [hx']
  ext j
  by_cases h : i = j <;> simp [Matrix.col, Matrix.smul_apply, h]

lemma fepome_selfDual_sesq_isometry_toMatrix {K W : Type} [Field K] [AddCommGroup W]
    [Module K W] {m : ℕ} {τ : K →+* K} (H : W →ₛₗ[τ] W →ₗ[K] K)
    (Φ : W ≃ₗ[K] (Fin m → K)) (f : W ≃ₗ[K] W) (A : Matrix (Fin m) (Fin m) K)
    (hA : ∀ i, A.mulVec (Pi.single i 1) = Φ (f (Φ.symm (Pi.single i 1))))
    (hiso : ∀ x y, H (f x) (f y) = H x y) :
    (A.map τ).transpose * (Matrix.of (fun i j => H (Φ.symm (Pi.single i 1))
      (Φ.symm (Pi.single j 1)))) * A =
      (Matrix.of (fun i j => H (Φ.symm (Pi.single i 1)) (Φ.symm (Pi.single j 1)))) := by
  let b : Fin m → W := fun i => Φ.symm (Pi.single i 1)
  have hcol : ∀ i, (∑ k, A k i • b k) = f (b i) := by
    intro i
    apply Φ.injective
    rw [map_sum]
    have h1 : ∀ k, Φ (A k i • b k) = A k i • Pi.single k 1 := by
      intro k
      rw [map_smul, LinearEquiv.apply_symm_apply]
    rw [Finset.sum_congr rfl fun k _ => h1 k]
    rw [← hA i]
    ext j
    simp [Matrix.mulVec, Pi.single_apply]
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, Matrix.of_apply]
  have h1 : ∀ x, (∑ y, τ (A y i) * H (b y) (b x)) = H (f (b i)) (b x) := by
    intro x
    rw [← hcol i, map_sum]
    rw [LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun y _ => by rw [map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul]
  have h2 : (∑ x, H (f (b i)) (b x) * A x j) = H (f (b i)) (f (b j)) := by
    rw [← hcol j, map_sum]
    exact Finset.sum_congr rfl fun x _ => by
      rw [LinearMap.map_smul, smul_eq_mul, mul_comm]
  have h3 : (∑ x, (∑ y, τ (A y i) * H (b y) (b x)) * A x j) =
      (∑ x, H (f (b i)) (b x) * A x j) :=
    Finset.sum_congr rfl fun x _ => by rw [h1 x]
  rw [h3, h2, hiso (b i) (b j)]

end

end CFSG
