module

public import Init.Classical
public import Init.Core
public import Init.Data.Zero
public import Init.SimpLemmas
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Data.Matrix.Basic

/-!
# Supplementary lemmas for `Mathlib.RingTheory.AlgebraicIndependent.Basic`

Lemmas about notions from `Mathlib.RingTheory.AlgebraicIndependent.Basic` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

lemma aeval_diagonal_eq {K : Type} [Field K] {ι : Type} [Fintype ι] [DecidableEq ι]
    (w : ι → K) (g : Polynomial K) :
    Polynomial.aeval (Matrix.diagonal w) g = Matrix.diagonal (fun a => g.eval (w a)) := by
  change Polynomial.aeval ((Matrix.diagonalAlgHom K) w) g = _
  rw [Polynomial.aeval_algHom_apply, Matrix.diagonalAlgHom_apply]
  ext a b; by_cases h : a = b <;> simp [h, Polynomial.aeval_fn_apply]

open Matrix in
lemma dvd_X_pow_three_sub_C_of_aeval_mulVec_eq_zero {L : Type} [Field L] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) L) {P : Polynomial L} (hirr : Irreducible P) {x : Fin n → L}
    (hx : x ≠ 0) {c : L} (hP : Polynomial.aeval A P *ᵥ x = 0)
    (hA3 : A ^ 3 = c • (1 : Matrix (Fin n) (Fin n) L)) :
    P ∣ Polynomial.X ^ 3 - Polynomial.C c := by
  have hCc : Polynomial.aeval A (Polynomial.X ^ 3 - Polynomial.C c) = 0 := by
    rw [Polynomial.aeval_sub, Polynomial.aeval_X_pow, Polynomial.aeval_C, hA3,
      Algebra.algebraMap_eq_smul_one, sub_self]
  by_contra hndvd
  have hcop : IsCoprime P (Polynomial.X ^ 3 - Polynomial.C c) :=
    hirr.coprime_iff_not_dvd.mpr hndvd
  obtain ⟨u, v, huv⟩ := hcop
  have key : Polynomial.aeval A (u * P + v * (Polynomial.X ^ 3 - Polynomial.C c)) *ᵥ x = 0 := by
    rw [Polynomial.aeval_add, Polynomial.aeval_mul, Polynomial.aeval_mul, Matrix.add_mulVec,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hP, hCc]
    simp
  rw [huv, Polynomial.aeval_one, Matrix.one_mulVec] at key
  exact hx key

open scoped Matrix in
open Polynomial Polynomial Matrix in
lemma ggA5q_aeval_mapMatrix {R S : Type*} [CommRing R] [CommRing S]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (f : R →+* S)
    (M : Matrix ι ι R) (p : R[X]) :
    aeval (M.map f) (p.map f) = (aeval M p).map f := by
  have key := Polynomial.map_aeval_eq_aeval_map
    (R := R) (S := Matrix ι ι R) (T := S) (U := Matrix ι ι S)
    (φ := f) (ψ := RingHom.mapMatrix f) ?_ p M
  · simpa [RingHom.mapMatrix_apply] using key.symm
  · ext r a b
    by_cases hab : a = b
    · simp [RingHom.mapMatrix_apply, Matrix.algebraMap_matrix_apply, hab]
    · simp [RingHom.mapMatrix_apply, Matrix.algebraMap_matrix_apply, hab]

section

open Polynomial
variable {p : ℕ} {K : Type} [Field K] [Finite K]

omit [Finite K] in
lemma cenUA_transpose_aeval {n : ℕ} (M : Matrix (Fin n) (Fin n) K) (g : K[X]) :
    Matrix.transpose (aeval M g) = aeval (Matrix.transpose M) g := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial m c =>
      rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial]
      simp only [Algebra.algebraMap_eq_smul_one, Matrix.transpose_smul,
        Matrix.transpose_pow, Matrix.smul_mul, Matrix.one_mul]

end

end CFSG
