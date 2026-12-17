module

public import Mathlib.Algebra.AffineMonoid.UniqueSums
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.LinearAlgebra.Eigenspace.Zero
public import Mathlib.RingTheory.Coalgebra.IsFrobenius
public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.HopfAlgebra.Basic
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.RingTheory.TotallySplit
public import Init.BinderNameHint
public import Init.Classical
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Fin.Basic
public import Init.Data.Fin.Lemmas
public import Init.Data.Int.Basic
public import Init.Data.Int.Order
public import Init.Data.List.Basic
public import Init.Data.List.FinRange
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.Zero
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.SimpLemmas
public import Mathlib.LinearAlgebra.Matrix.InvariantBasisNumber

/-!
# Supplementary lemmas for `Mathlib.Data.Matrix.Mul`

Lemmas about notions from `Mathlib.Data.Matrix.Mul` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem burnsideF4m_matrix_frob {K ι : Type} [Field K] [Fintype ι] [DecidableEq ι]
    (σ : K →+* K) (Bm Bi : Matrix (Fin 4) (Fin 4) K) (hBiBm : Bi * Bm = 1)
    (P : Matrix (Fin 4) ι K) (Q : Matrix ι (Fin 4) K) (hPs : P.map σ = P) (hQs : Q.map σ = Q)
    (g : Matrix ι ι K) :
    Bm * (Bi * (Bm * P * g * (Q * Bi)) * Bm).map σ * Bi = Bm * P * g.map σ * (Q * Bi) := by
  have e1 : Bi * (Bm * P * g * (Q * Bi)) * Bm = P * g * Q := by
    rw [show Bi * (Bm * P * g * (Q * Bi)) * Bm = (Bi * Bm) * P * g * Q * (Bi * Bm) by
      simp only [Matrix.mul_assoc], hBiBm, Matrix.one_mul, Matrix.mul_one]
  rw [e1, Matrix.map_mul, Matrix.map_mul, hPs, hQs]
  simp only [Matrix.mul_assoc]

open Matrix in
theorem eigen_of_commute_vecMulVec {K : Type*} [Field K] {A : Matrix (Fin 3) (Fin 3) K}
    {c ℓ : Fin 3 → K} (hc0 : c ≠ 0) (hℓ0 : ℓ ≠ 0)
    (h : A * vecMulVec c ℓ = vecMulVec c ℓ * A) :
    ∃ β : K, A *ᵥ c = β • c ∧ ℓ ᵥ* A = β • ℓ := by
  obtain ⟨i, hi⟩ : ∃ i, ℓ i ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hℓ0 (funext hcon)
  obtain ⟨k, hk⟩ : ∃ k, c k ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hc0 (funext hcon)
  have hentry : ∀ a b, (A *ᵥ c) a * ℓ b = c a * (ℓ ᵥ* A) b := by
    intro a b
    have := congrFun₂ h a b
    rw [mul_vecMulVec, vecMulVec_mul] at this
    simpa [vecMulVec_apply] using this
  set β : K := (ℓ ᵥ* A) i * (ℓ i)⁻¹ with hβ
  have hAc : A *ᵥ c = β • c := by
    funext a
    have := hentry a i
    simp only [Pi.smul_apply, smul_eq_mul, hβ]
    field_simp
    linear_combination this
  refine ⟨β, hAc, ?_⟩
  funext b
  have := hentry k b
  rw [show (A *ᵥ c) k = β * c k by rw [hAc]; rfl] at this
  simp only [Pi.smul_apply, smul_eq_mul]
  apply mul_left_cancel₀ hk
  linear_combination -this

theorem even_card_of_sq_add_self_add_one {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ}
    (hM : M * M + M + 1 = 0) (J : Finset (Fin n)) (hJ : ∀ a ∉ J, ∀ c ∈ J, M a c = 0) :
    Even J.card := by
  classical
  let N : Matrix J J ℤ := fun a c => M a c
  have hN : N * N + N + 1 = 0 := by
    ext a c
    have h := congrFun (congrFun hM a) c
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.one_apply, Matrix.zero_apply] at h ⊢
    have hsum : ∑ b : Fin n, M a b * M b c = ∑ b : J, N a b * N b c := by
      rw [← Finset.sum_subset (Finset.subset_univ J) fun b _ hb => by
        rw [hJ b hb c c.2, mul_zero]]
      exact (Finset.sum_coe_sort J fun b => M a b * M b c).symm
    rw [hsum] at h
    have e : ((a : Fin n) = c) ↔ a = c := Subtype.ext_iff.symm
    simpa only [e] using h
  have hNN : N * N = -N - 1 := by
    rw [← sub_eq_zero, ← hN]
    abel
  have h3 : ((2 : ℤ) • N + 1) * ((2 : ℤ) • N + 1) = (-3 : ℤ) • (1 : Matrix J J ℤ) := by
    rw [add_mul, mul_add, mul_add, mul_one, one_mul, mul_one, smul_mul_smul_comm, hNN]
    module
  have hdet := congrArg Matrix.det h3
  rw [Matrix.det_mul, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_coe] at hdet
  by_contra hodd
  rw [Nat.not_even_iff_odd] at hodd
  rw [Odd.neg_pow hodd] at hdet
  have h1 : 0 ≤ ((2 : ℤ) • N + 1).det * ((2 : ℤ) • N + 1).det := mul_self_nonneg _
  have h2 : (0 : ℤ) < 3 ^ J.card := by positivity
  linarith

theorem exists_eq_of_commute {K : Type*} [Field K] {s z : Matrix (Fin 2) (Fin 2) K}
    (hs : ∀ c : K, s ≠ c • (1 : Matrix (Fin 2) (Fin 2) K)) (hz : z * s = s * z) :
    ∃ μ ν : K, z = μ • (1 : Matrix (Fin 2) (Fin 2) K) + ν • s := by
  obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d : K, s = !![a, b; c, d] := ⟨_, _, _, _, s.eta_fin_two⟩
  obtain ⟨z₁, z₂, z₃, z₄, rfl⟩ : ∃ z₁ z₂ z₃ z₄ : K, z = !![z₁, z₂; z₃, z₄] :=
    ⟨_, _, _, _, z.eta_fin_two⟩
  rw [Matrix.mul_fin_two, Matrix.mul_fin_two] at hz
  have e00 := congrFun (congrFun hz 0) 0
  have e01 := congrFun (congrFun hz 0) 1
  have e10 := congrFun (congrFun hz 1) 0
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one] at e00 e01 e10
  have f1 : z₂ * c = b * z₃ := by linear_combination e00
  have f2 : b * (z₁ - z₄) = (a - d) * z₂ := by linear_combination e01
  have f3 : c * (z₁ - z₄) = (a - d) * z₃ := by linear_combination -e10
  have hns : ¬ (b = 0 ∧ c = 0 ∧ a = d) := by
    rintro ⟨rfl, rfl, rfl⟩
    apply hs a
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  obtain ⟨ν, hν1, hν2, hν3⟩ : ∃ ν : K, z₁ - z₄ = ν * (a - d) ∧ z₂ = ν * b ∧ z₃ = ν * c := by
    by_cases had : a - d = 0
    · have had' : a = d := sub_eq_zero.mp had
      by_cases hb : b = 0
      · have hc : c ≠ 0 := fun hc => hns ⟨hb, hc, had'⟩
        refine ⟨z₃ / c, ?_, ?_, by field_simp⟩
        · rw [had, mul_zero]
          have : c * (z₁ - z₄) = 0 := by rw [f3, had, zero_mul]
          exact (mul_eq_zero.mp this).resolve_left hc
        · rw [hb, mul_zero]
          have : z₂ * c = 0 := by rw [f1, hb, zero_mul]
          exact (mul_eq_zero.mp this).resolve_right hc
      · refine ⟨z₂ / b, ?_, by field_simp, ?_⟩
        · rw [had, mul_zero]
          have : b * (z₁ - z₄) = 0 := by rw [f2, had, zero_mul]
          exact (mul_eq_zero.mp this).resolve_left hb
        · field_simp
          linear_combination -f1
    · refine ⟨(z₁ - z₄) / (a - d), by field_simp, ?_, ?_⟩
      · field_simp
        linear_combination -f2
      · field_simp
        linear_combination -f3
  refine ⟨z₄ - ν * d, ν, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  · linear_combination hν1
  · linear_combination hν2
  · linear_combination hν3

theorem heisGen_diag_comm {F : Type*} [Field F] {p : ℕ} (s t : Fin p → F) :
    Matrix.diagonal s * Matrix.diagonal t = Matrix.diagonal t * Matrix.diagonal s := by
  rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  exact mul_comm _ _

open Matrix in
theorem linConj_exists_mulVec_ne_zero {K : Type} [Field K] {N : Matrix (Fin 3) (Fin 3) K}
    (hN : N ≠ 0) : ∃ x : Fin 3 → K, N *ᵥ x ≠ 0 := by
  by_contra h
  push Not at h
  apply hN
  ext i j
  have h1 := congrFun (h (Pi.single j 1)) i
  simpa [Matrix.mulVec_single_one] using h1

theorem matrix_pow_card_eq_zero {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    {N : Matrix ι ι K} (hN : IsNilpotent N) : N ^ Fintype.card ι = 0 := by
  have h := Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hN
  have h2 : N.charpoly = Polynomial.X ^ Fintype.card ι := sub_eq_zero.mp h.eq_zero
  have h3 := Matrix.aeval_self_charpoly N
  rwa [h2, map_pow, Polynomial.aeval_X] at h3

theorem mul_eq_mul_of_conj_eq {F : Type} [Field F] {X X' G : Matrix (Fin 3) (Fin 3) F}
    (hX'X : X' * X = 1) (hc : X * G * X' = G) : X * G = G * X := by
  calc X * G = X * G * (X' * X) := by rw [hX'X, mul_one]
    _ = X * G * X' * X := by rw [mul_assoc (X * G) X' X]
    _ = G * X := by rw [hc]

lemma nbrpom_dotProduct_mulVec_transpose {ι F : Type} [Fintype ι] [CommSemiring F]
    (M : Matrix ι ι F) (x y : ι → F) :
    dotProduct (M.mulVec x) y = dotProduct x (M.transpose.mulVec y) := by
  exact ((Matrix.dotProduct_mulVec x M.transpose y).trans
    (by rw [Matrix.vecMul_transpose])).symm

theorem pow_card_eq_zero_of_isNilpotent {F : Type*} [Field F] {n : Type*} [Fintype n]
    [DecidableEq n] {N : Matrix n n F} (h : IsNilpotent N) : N ^ Fintype.card n = 0 := by
  have h1 : N.charpoly = Polynomial.X ^ Fintype.card n :=
    sub_eq_zero.mp (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent h).eq_zero
  have h2 := Matrix.aeval_self_charpoly N
  rw [h1] at h2
  simpa using h2

open Matrix in
theorem pow_eq_one_of_mulVec_eq_smul {K : Type*} [Field K] {n : Type*} [Fintype n]
    [DecidableEq n] {N : Matrix n n K} {ℓ : ℕ} (hN : N ^ ℓ = 1) {ζ : K} {v : n → K}
    (hv : v ≠ 0) (hNv : N *ᵥ v = ζ • v) : ζ ^ ℓ = 1 := by
  have key : ∀ k : ℕ, (N ^ k) *ᵥ v = ζ ^ k • v := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ← Matrix.mulVec_mulVec, hNv, Matrix.mulVec_smul, ih, smul_smul, pow_succ']
  have h1 := key ℓ
  rw [hN, Matrix.one_mulVec] at h1
  by_contra hne
  have h2 : (ζ ^ ℓ - 1) • v = 0 := by rw [sub_smul, one_smul, ← h1, sub_self]
  rcases smul_eq_zero.mp h2 with h3 | h3
  · exact hne (sub_eq_zero.mp h3)
  · exact hv h3

theorem pow_mul_eq_smul {K : Type} [Field K] {X M : Matrix (Fin 3) (Fin 3) K} {d : K}
    (hXM : X * M = d • (M * X)) (m : ℕ) : X ^ m * M = d ^ m • (M * X ^ m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    calc X ^ (m + 1) * M = X ^ m * (X * M) := by rw [pow_succ, Matrix.mul_assoc]
      _ = X ^ m * (d • (M * X)) := by rw [hXM]
      _ = d • (X ^ m * (M * X)) := by rw [Matrix.mul_smul]
      _ = d • ((X ^ m * M) * X) := by rw [Matrix.mul_assoc]
      _ = d • ((d ^ m • (M * X ^ m)) * X) := by rw [ih]
      _ = d • (d ^ m • (M * X ^ m * X)) := by rw [Matrix.smul_mul]
      _ = d ^ (m + 1) • (M * X ^ (m + 1)) := by
          rw [smul_smul, pow_succ' d m, pow_succ X m, ← Matrix.mul_assoc]

theorem pow_three_eq_zero_of_isNilpotent {K : Type*} [Field K] {N : Matrix (Fin 3) (Fin 3) K}
    (h : IsNilpotent N) : N ^ 3 = 0 := by
  have hφ : IsNilpotent (Matrix.toLinAlgEquiv' N) := h.map (Matrix.toLinAlgEquiv' : _ ≃ₐ[K] _)
  have hc := hφ.charpoly_eq_X_pow_finrank
  have h0 := LinearMap.aeval_self_charpoly (Matrix.toLinAlgEquiv' N)
  rw [hc, map_pow, Polynomial.aeval_X, Module.finrank_fin_fun] at h0
  exact (Matrix.toLinAlgEquiv' (R := K) (n := Fin 3)).injective (by rw [map_pow, h0, map_zero])

theorem pow_three_eq_zero_of_isNilpotent' {K : Type} [Field K] {N : Matrix (Fin 3) (Fin 3) K}
    (hN : IsNilpotent N) : N ^ 3 = 0 := by
  have hcp := Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hN
  have hcp' : N.charpoly = Polynomial.X ^ 3 := by
    have := hcp.eq_zero
    rwa [sub_eq_zero, Fintype.card_fin] at this
  have h := Matrix.aeval_self_charpoly N
  rw [hcp'] at h
  simpa using h

open scoped MatrixGroups Matrix in
open Matrix in
public theorem vecMulVec_mulVec' {K : Type} [Field K] (v w x : Fin 3 → K) :
    vecMulVec v w *ᵥ x = (w ⬝ᵥ x) • v := by
  rw [vecMulVec_mulVec, op_smul_eq_smul]

open scoped MatrixGroups Matrix in
open Matrix in
theorem vecMulVec_mul_self {F : Type} [Field F] {u φ : Fin 3 → F} (hφu : φ ⬝ᵥ u = 0) :
    vecMulVec u φ * vecMulVec u φ = 0 := by
  rw [vecMulVec_mul_vecMulVec, hφu, zero_smul, vecMulVec_zero]

section

open Matrix
variable {E : Type} [Field E]

theorem pow_mulVec_of_eigen {M : Matrix (Fin 3) (Fin 3) E} {v : Fin 3 → E} {μ : E}
    (h : M *ᵥ v = μ • v) (n : ℕ) : M ^ n *ᵥ v = μ ^ n • v := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, h, smul_smul, pow_succ]

end

section

open Matrix
variable {E : Type} [Field E] [Finite E] [CharP E 3]

omit [Finite E] [CharP E 3] in
theorem eq_smul_one_of_mul_eq {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι']
    [DecidableEq ι'] {g : Matrix ι ι E} {Q : Matrix ι ι' E} {Q' : Matrix ι' ι E}
    {D : Matrix ι' ι' E}
    {d : E} (h1 : Q * Q' = 1) (hgQ : g * Q = Q * D) (hD : D = d • 1) : g = d • 1 := by
  calc g = g * (Q * Q') := by rw [h1, Matrix.mul_one]
    _ = (g * Q) * Q' := by rw [Matrix.mul_assoc]
    _ = d • 1 := by
        rw [hgQ, hD, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, h1]

end

section

open Matrix
variable {F : Type*} [Field F] {p : ℕ}

theorem diagonal_mul_diagonal_inv {t : Fin p → F} (ht : ∀ i, t i ≠ 0) :
    diagonal t * diagonal t⁻¹ = 1 := by
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  simp [ht i]

end

section

open Matrix
variable {F : Type} [Field F]

theorem entry_rel {M : Matrix (Fin 6) (Fin 6) F} {φ : F ≃+* F} {t : Fin 6 → F}
    (h : M * (diagonal t).map φ = diagonal t * M) (i j : Fin 6) :
    M i j * φ (t j) = t i * M i j := by
  have h1 := congrFun (congrFun h i) j
  rwa [diagonal_map (map_zero φ), mul_diagonal, diagonal_mul] at h1

theorem exists_ne_zero_mulVec {M : Matrix (Fin 4) (Fin 4) F} (hM : M ≠ 0) :
    ∃ u : Fin 4 → F, M *ᵥ u ≠ 0 := by
  by_contra h
  push Not at h
  apply hM
  apply Matrix.ext_of_mulVec_single
  intro k
  rw [h, Matrix.zero_mulVec]

theorem mk_dot_mulVec (a : Matrix (Fin 4) (Fin 4) F) (x w : Fin 4 → F) :
    (a *ᵥ x) ⬝ᵥ w = x ⬝ᵥ (aᵀ *ᵥ w) := by
  rw [← Matrix.vecMul_transpose, Matrix.dotProduct_mulVec]

theorem mulVec_three (M : Matrix (Fin 3) (Fin 3) F) (v : Fin 3 → F) (i : Fin 3) :
    (M *ᵥ v) i = M i 0 * v 0 + M i 1 * v 1 + M i 2 * v 2 := by
  simp [mulVec, dotProduct, Fin.sum_univ_three]

theorem mul_apply_two (A B : Matrix (Fin 2) (Fin 2) F) (i j : Fin 2) :
    (A * B) i j = A i 0 * B 0 j + A i 1 * B 1 j := by
  rw [Matrix.mul_apply, Fin.sum_univ_two]

theorem mul_submatrix {A P : Matrix (Fin 3) (Fin 3) F} {e : Fin 3 → F}
    (hAP : A * P = P * diagonal e) (τ : Equiv.Perm (Fin 3)) :
    A * P.submatrix id τ = P.submatrix id τ * diagonal (e ∘ τ) := by
  rw [← Matrix.submatrix_diagonal_equiv, ← Matrix.submatrix_mul _ _ _ _ _ τ.bijective, ← hAP,
    Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, Matrix.submatrix_id_id]

theorem sc_mul_sc (a b : F) : (a • 1 : Matrix (Fin 2) (Fin 2) F) * (b • 1) = (a * b) • 1 := by
  rw [Matrix.smul_mul, Matrix.one_mul, smul_smul]

end

section

open Matrix
variable {F : Type} [Field F] {n : ℕ}

theorem ctua_comm_one_add {A S : Matrix (Fin n) (Fin n) F} (h : A * (1 + S) = (1 + S) * A) :
    A * S = S * A := by
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul] at h
  exact add_left_cancel h

theorem eq_one_of_forall_mulVec {M : Matrix (Fin n) (Fin n) F} (h : ∀ v, M *ᵥ v = v) : M = 1 := by
  ext i j
  have := congrFun (h (Pi.single j 1)) i
  simpa [mulVec_single_one, Matrix.one_apply, Pi.single_apply, eq_comm] using this

theorem map_mulVec_comp (σ : F ≃+* F) (A : Matrix (Fin n) (Fin n) F) (v : Fin n → F) :
    A.map σ *ᵥ (⇑σ ∘ v) = ⇑σ ∘ (A *ᵥ v) := by
  funext i
  exact (RingHom.map_mulVec (σ : F →+* F) A v i).symm

theorem singerU_diagonal_mulVec_single (d : Fin n → F) (c : Fin n) :
    Matrix.diagonal d *ᵥ Pi.single c 1 = d c • Pi.single c 1 := by
  funext a
  by_cases h : a = c
  · subst h; simp [Matrix.mulVec_single]
  · simp [Matrix.mulVec_single, h]

end

section

open Matrix
variable {K : Type*} [Field K]

theorem eq_diagonal_of_mul_diagonal_eq {δ : Fin 3 → K} (hδ : Function.Injective δ)
    {A : Matrix (Fin 3) (Fin 3) K} (h : A * diagonal δ = diagonal δ * A) :
    A = diagonal fun i => A i i := by
  ext i j
  rcases eq_or_ne i j with rfl | hij
  · simp
  · rw [Matrix.diagonal_apply_ne _ hij]
    have e := congrFun (congrFun h i) j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at e
    have e' : A i j * (δ j - δ i) = 0 := by linear_combination e
    exact (mul_eq_zero.1 e').resolve_right (sub_ne_zero.2 fun h' => hij (hδ h'.symm))

theorem exists_eq_smul_one_add_smul_of_mul_eq_mul {x M : Matrix (Fin 2) (Fin 2) K}
    (hx : ¬ (x 0 1 = 0 ∧ x 1 0 = 0 ∧ x 0 0 = x 1 1)) (hM : M * x = x * M) :
    ∃ s r : K, M = s • (1 : Matrix (Fin 2) (Fin 2) K) + r • x := by
  have e00 := congrFun (congrFun hM 0) 0
  have e01 := congrFun (congrFun hM 0) 1
  have e10 := congrFun (congrFun hM 1) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at e00 e01 e10
  by_cases hb : x 0 1 = 0
  · by_cases hc : x 1 0 = 0
    · have hd : x 0 0 - x 1 1 ≠ 0 := sub_ne_zero.2 fun h => hx ⟨hb, hc, h⟩
      have h01 : M 0 1 = 0 := by
        have : M 0 1 * (x 0 0 - x 1 1) = 0 := by
          rw [hb] at e01; linear_combination -e01
        exact (mul_eq_zero.1 this).resolve_right hd
      have h10 : M 1 0 = 0 := by
        have : M 1 0 * (x 0 0 - x 1 1) = 0 := by
          rw [hc] at e10; linear_combination e10
        exact (mul_eq_zero.1 this).resolve_right hd
      refine ⟨M 0 0 - (M 0 0 - M 1 1) / (x 0 0 - x 1 1) * x 0 0,
        (M 0 0 - M 1 1) / (x 0 0 - x 1 1), ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hb, hc, h01, h10]
      field_simp
      ring
    · refine ⟨M 0 0 - M 1 0 / x 1 0 * x 0 0, M 1 0 / x 1 0, ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp
      · field_simp
        linear_combination e00
      · field_simp
      · field_simp
        linear_combination e10
  · refine ⟨M 0 0 - M 0 1 / x 0 1 * x 0 0, M 0 1 / x 0 1, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp
    · field_simp
    · field_simp
      linear_combination -e00
    · field_simp
      linear_combination -e01

theorem matrix_eq_zero_of_mulVec {M : Matrix (Fin 3) (Fin 3) K} (h : ∀ v, M *ᵥ v = 0) :
    M = 0 := by
  ext i j
  have := congrFun (h (Pi.single j 1)) i
  rwa [mulVec_single_one] at this

end

section

open Matrix
variable {K : Type*} [Field K] {n : ℕ}

theorem mul_sub_one_mulVec (M N : Matrix (Fin n) (Fin n) K) (x : Fin n → K) :
    (M * N - 1) *ᵥ x = (M - 1) *ᵥ (N *ᵥ x) + (N - 1) *ᵥ x := by
  rw [mulVec_mulVec, ← add_mulVec]
  congr 1
  noncomm_ring

end

section

open Matrix
variable {K : Type} [Field K]

theorem diag_comm (d σ : Fin 4 → K) :
    Matrix.diagonal σ * Matrix.diagonal d = Matrix.diagonal d * Matrix.diagonal σ := by
  rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  exact mul_comm _ _

theorem entry_eq_zero_of_commute_diagonal {m : Matrix (Fin 3) (Fin 3) K} {d : Fin 3 → K}
    (h : m * diagonal d = diagonal d * m) {r s : Fin 3} (hrs : d r ≠ d s) : m r s = 0 := by
  have h1 := congrFun (congrFun h r) s
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at h1
  have h2 : (d s - d r) * m r s = 0 := by linear_combination h1
  exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr (Ne.symm hrs))

theorem eq_of_mulVec_eq {M N : Matrix (Fin 5) (Fin 5) K} (h : ∀ v, M *ᵥ v = N *ᵥ v) : M = N :=
  Matrix.ext_of_mulVec_single fun _ => h _

theorem eq_zero_of_forall_mulVec {B : Matrix (Fin 3) (Fin 3) K}
    (h : ∀ x, B *ᵥ x = 0) : B = 0 := by
  apply Matrix.toLin'.injective
  refine LinearMap.ext fun x => ?_
  simp [h]

theorem exists_dot_one {r : Fin 3 → K} (hr : r ≠ 0) :
    ∃ x : Fin 3 → K, r ⬝ᵥ x = 1 := by
  obtain ⟨i, hi⟩ : ∃ i, r i ≠ 0 := Function.ne_iff.1 hr
  refine ⟨Pi.single i (r i)⁻¹, ?_⟩
  rw [dotProduct_single]
  exact mul_inv_cancel₀ hi

theorem exists_mulVec_ne_zero24 {N : Matrix (Fin 2) (Fin 2) K} (hN : N ≠ 0) :
    ∃ w, N *ᵥ w ≠ 0 := by
  by_contra h
  push Not at h
  apply hN
  ext i j
  have := congrFun (h (Pi.single j 1)) i
  simpa [Matrix.mulVec_single] using this

theorem l3bf_diag_entry {Y : Matrix (Fin 3) (Fin 3) K} {d d' : Fin 3 → K}
    (h : Y * diagonal d = diagonal d' * Y) (a b : Fin 3) : Y a b * d b = d' a * Y a b := by
  have := congrFun (congrFun h a) b
  rwa [mul_diagonal, diagonal_mul] at this

theorem matrix_eq_of_mulVec {A B : Matrix (Fin 3) (Fin 3) K} (h : ∀ x, A *ᵥ x = B *ᵥ x) :
    A = B :=
  Matrix.toLin'.injective (LinearMap.ext fun x => by
    rw [Matrix.toLin'_apply', Matrix.toLin'_apply', Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, h])

theorem matrix_eq_of_mulVec_sp {A B : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) K}
    (h : ∀ x, A *ᵥ x = B *ᵥ x) : A = B :=
  Matrix.toLin'.injective (LinearMap.ext fun x => by
    rw [Matrix.toLin'_apply', Matrix.toLin'_apply', Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, h])

theorem mulVec_dotProduct_eq {ι : Type} [Fintype ι] (M : Matrix ι ι K) (a b : ι → K) :
    (M *ᵥ a) ⬝ᵥ b = a ⬝ᵥ (Mᵀ *ᵥ b) := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose, dotProduct_comm]

theorem mulVec_single_one_apply (A : Matrix (Fin 3) (Fin 3) K) (i j : Fin 3) :
    (A *ᵥ Pi.single j 1) i = A i j := by
  rw [Matrix.mulVec_single_one, Matrix.col_apply]

theorem mul_mul_transpose_apply (A M B : Matrix (Fin 2) (Fin 2) K) (i j : Fin 2) :
    (A * M * Bᵀ) i j = A i 0 * (M 0 0 * B j 0 + M 0 1 * B j 1) +
      A i 1 * (M 1 0 * B j 0 + M 1 1 * B j 1) := by
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply]
  ring

theorem one_add_pow_of_sq_eq_zero {N : Matrix (Fin 2) (Fin 2) K} (hN : N * N = 0) (k : ℕ) :
    (1 + N) ^ k = 1 + (k : K) • N := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, add_mul, one_mul, mul_add, mul_one, Matrix.smul_mul, hN, smul_zero,
      add_zero]
    push_cast
    rw [add_smul, one_smul]
    abel

theorem one_add_pow_of_sq_zero {m : ℕ} {N : Matrix (Fin m) (Fin m) K} (hN : N * N = 0)
    (k : ℕ) : (1 + N) ^ k = 1 + (k : K) • N := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, add_mul, one_mul, mul_add, mul_one, smul_mul_assoc, hN, smul_zero,
      add_zero, Nat.cast_succ, add_smul, one_smul]
    abel

theorem pow_succ_mulVec {ι : Type} [Fintype ι] [DecidableEq ι] (N : Matrix ι ι K) (k : ℕ)
    (v : ι → K) : N ^ (k + 1) *ᵥ v = N *ᵥ (N ^ k *ᵥ v) := by
  rw [pow_succ', ← Matrix.mulVec_mulVec]

theorem spDot_mulVec_left (N : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) K)
    (x w : Fin 2 ⊕ Fin 2 → K) : (N *ᵥ x) ⬝ᵥ w = x ⬝ᵥ (Nᵀ *ᵥ w) := by
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

theorem transpose_mul_mul_apply {ι : Type*} [Fintype ι] (A J : Matrix ι ι K) (k l : ι) :
    (Aᵀ * J * A) k l = (fun r => A r k) ⬝ᵥ (J *ᵥ fun s => A s l) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

end

section

open Matrix
variable {K : Type} [Field K] {d : ℕ}

theorem pow_apply_diag_of_col {D : Matrix (Fin d) (Fin d) K} {x : Fin d}
    (hc : ∀ k, k ≠ x → D k x = 0) (m : ℕ) : (D ^ m) x x = D x x ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Matrix.mul_apply, Finset.sum_eq_single x (fun k _ hk => by rw [hc k hk,
      mul_zero]) (by simp), ih, pow_succ]

theorem quad_congr (H M : Matrix (Fin d) (Fin d) K) (x : Fin d → K) :
    x ⬝ᵥ (Hᵀ * M * H) *ᵥ x = (H *ᵥ x) ⬝ᵥ M *ᵥ (H *ᵥ x) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

end

section

open Matrix
variable {K : Type} [Field K] {n : ℕ}

theorem mulVec_pow_eigen {A : Matrix (Fin n) (Fin n) K} {v : Fin n → K} {κ : K}
    (h : A *ᵥ v = κ • v) (m : ℕ) : (A ^ m) *ᵥ v = κ ^ m • v := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, h, smul_smul, pow_succ]

theorem vecMulVec_mulVec_apply (a b v : Fin n → K) :
    Matrix.vecMulVec a b *ᵥ v = (b ⬝ᵥ v) • a := by
  ext i
  simp [Matrix.mulVec, Matrix.vecMulVec, dotProduct, Finset.mul_sum, mul_comm,
    mul_left_comm]

end

section

open Matrix
variable {K : Type} [Field K] {p : ℕ} [Finite K]

omit [Finite K] in
theorem eq_zero_of_forall_mulVec_eq_zero {M : Matrix (Fin p) (Fin p) K} (h : ∀ u, M *ᵥ u = 0) :
    M = 0 := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [h, Matrix.zero_mulVec]

end

section

open Matrix
variable {K : Type} [Field K] {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]

omit [Nonempty ι] in
theorem ext_mulVec {M M' : Matrix ι ι K} (hMM : ∀ v, M *ᵥ v = M' *ᵥ v) : M = M' := by
  ext i j
  have := congrFun (hMM (Pi.single j 1)) i
  simpa using this

end

section

open Matrix
variable {k : Type*} [Field k] {d : ℕ}

theorem one_map (s : k ≃+* k) : (1 : Matrix (Fin d) (Fin d) k).map s = 1 :=
  Matrix.map_one _ (map_zero s) (map_one s)

end

section

open Matrix
variable {k : Type*} [Field k] {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem map_mul_ringEquiv' (σ : k ≃+* k) (X Y : Matrix ι ι k) : (X * Y).map σ = X.map σ * Y.map σ :=
  Matrix.map_mul (f := (σ : k →+* k))

omit [Fintype ι] in
theorem map_one_ringEquiv (σ : k ≃+* k) : (1 : Matrix ι ι k).map σ = 1 :=
  Matrix.map_one _ (map_zero σ) (map_one σ)

end

section

open Matrix
variable {m : ℕ} {K : Type} [Field K]

theorem mulVec_one_add_vecMulVec (u v x : Fin m → K) :
    (1 + vecMulVec u v) *ᵥ x = x + (v ⬝ᵥ x) • u := by
  rw [add_mulVec, one_mulVec, vecMulVec_mulVec, op_smul_eq_smul]

end

section

open Matrix
variable {r : ℕ} {K : Type} [Field K]

theorem coord_mulVec (σ : K ≃+* K) (M : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) K)
    (w : Fin r ⊕ Fin r → K) :
    (fun i => σ ((M *ᵥ w) i)) = M.map σ *ᵥ fun i => σ (w i) := by
  funext i
  exact RingHom.map_mulVec σ.toRingHom M w i

end

section

open Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι] {F : Type} [Field F]

theorem gl_ext {M N : Matrix ι ι F} (h : ∀ x : ι → F, M *ᵥ x = N *ᵥ x) : M = N :=
  (LinearEquiv.injective Matrix.toLin') (LinearMap.ext h)

end

section

open Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [Field K]

theorem mul_apply_of_row {A B : Matrix ι ι K} {i : ι} (h : ∀ j, A i j = (1 : Matrix ι ι K) i j)
    (j : ι) : (A * B) i j = B i j := by
  simp [Matrix.mul_apply, h, Matrix.one_apply]

end

section

open Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [Field K] (M : Matrix ι ι K)

omit [DecidableEq ι] in
theorem dotProduct_conj (A M : Matrix ι ι K) (x y : ι → K) :
    (A *ᵥ x) ⬝ᵥ (M *ᵥ (A *ᵥ y)) = x ⬝ᵥ ((Aᵀ * M * A) *ᵥ y) := by
  rw [Matrix.mulVec_mulVec, ← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec, Matrix.mul_assoc]

end

section

open Matrix Module
variable {K : Type} [Field K]

end

section

open scoped Classical
open Matrix Finset
variable {L : Type} [Field L]

theorem diag_mul_apply {M N : Matrix (Fin 6) (Fin 6) L}
    (hM : ∀ i j, i ≠ j → M i j = 0) (_hN : ∀ i j, i ≠ j → N i j = 0) (i : Fin 6) :
    (M * N) i i = M i i * N i i := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · intro k _ hk
    rw [hM i k (Ne.symm hk), zero_mul]
  · intro h; exact absurd (Finset.mem_univ i) h

end

section

open scoped Fin.NatCast Fin.CommRing
open Matrix
variable {K : Type} [Field K]

theorem singerUF_mulVec_e0 {p : ℕ} [NeZero p] (M : Matrix (Fin p) (Fin p) K) (j : Fin p) :
    (M *ᵥ Pi.single 0 1) j = M j 0 := by
  rw [mulVec_single_one, col_apply]

end

section

open scoped IsMulCommutative Matrix
variable {F : Type*} [Field F] {n : ℕ}

end

section

open scoped Matrix
variable {K : Type*} [Field K] {n : ℕ}

theorem rowMul (P A : Matrix (Fin n) (Fin n) K) (i : Fin n) : (P * A) i = P i ᵥ* A := by
  funext j
  rw [Matrix.mul_apply, Matrix.vecMul, dotProduct]

end

section

open scoped Matrix commutatorElement
variable {K : Type} [Field K]

theorem matrix_eq_of_mulVec_eq {n : ℕ} {A B : Matrix (Fin n) (Fin n) K}
    (h : ∀ v, A *ᵥ v = B *ᵥ v) : A = B :=
  Matrix.toLin'.injective (LinearMap.ext fun v => by simpa using h v)

end

section

open scoped Matrix commutatorElement
variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [Field K]

theorem matrix_eq_of_dotProduct {M N : Matrix ι ι K}
    (h : ∀ v w : ι → K, v ⬝ᵥ (M *ᵥ w) = v ⬝ᵥ (N *ᵥ w)) : M = N := by
  ext i j
  have := h (Pi.single i 1) (Pi.single j 1)
  simpa [Matrix.mulVec_single_one] using this

end

section

open scoped MatrixGroups
open Matrix
variable {F : Type} [Field F] {U : Matrix (Fin 4) (Fin 4) F}

set_option autoImplicit false in
theorem mulVec_sq (hU : U * U = -1) (v : Fin 4 → F) :
    U *ᵥ (U *ᵥ v) = -v := by
  rw [Matrix.mulVec_mulVec, hU, Matrix.neg_mulVec, Matrix.one_mulVec]

end

section

open scoped MatrixGroups
open Matrix
variable {K : Type*} [Field K] {m : ℕ}

end

section

open scoped MatrixGroups
variable {K : Type} [Field K]

theorem commute_of_commute_nonscalar {B X Y : Matrix (Fin 2) (Fin 2) K}
    (hB : B 0 1 ≠ 0 ∨ B 1 0 ≠ 0 ∨ B 0 0 ≠ B 1 1) (hX : X * B = B * X) (hY : Y * B = B * Y) :
    X * Y = Y * X := by
  have eX : ∀ i j, (X * B) i j = (B * X) i j := fun i j => by rw [hX]
  have eY : ∀ i j, (Y * B) i j = (B * Y) i j := fun i j => by rw [hY]
  have x00 := eX 0 0
  have x01 := eX 0 1
  have x10 := eX 1 0
  have y00 := eY 0 0
  have y01 := eY 0 1
  have y10 := eY 1 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at x00 x01 x10 y00 y01 y10
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [Matrix.mul_apply, Fin.sum_univ_two] <;>
    rcases hB with hb | hc | had <;> grind

end

section

open scoped Pointwise
open Matrix
variable {K : Type} [Field K]

theorem eq_smul_of_forall {m : Matrix (Fin 3) (Fin 3) K} {c : K}
    (h : ∀ v : Fin 3 → K, m *ᵥ v = c • v) : m = c • 1 := by
  apply (Matrix.toLin' (R := K)).injective
  ext v i
  simp [h]

end

section

open scoped commutatorElement
open Matrix
variable {F : Type} [Field F]

theorem mat_prod_zero {A B : Matrix (Fin 3) (Fin 3) F} (hA : A * A = 0)
    (hB : B * B = 0) (hAB : A * B = B * A) : A * B = 0 := by
  by_contra h
  obtain ⟨x, hx⟩ : ∃ x : Fin 3 → F, (A * B) *ᵥ x ≠ 0 := by
    by_contra! h'
    exact h (Matrix.ext_of_mulVec_single fun i => by rw [h', Matrix.zero_mulVec])
  have e1 : A *ᵥ (A *ᵥ x) = 0 := by rw [Matrix.mulVec_mulVec, hA, Matrix.zero_mulVec]
  have e2 : B *ᵥ (B *ᵥ x) = 0 := by rw [Matrix.mulVec_mulVec, hB, Matrix.zero_mulVec]
  have e3 : A *ᵥ (B *ᵥ x) = (A * B) *ᵥ x := Matrix.mulVec_mulVec _ _ _
  have e4 : B *ᵥ (A *ᵥ x) = (A * B) *ᵥ x := by rw [Matrix.mulVec_mulVec, hAB]
  have e5 : A *ᵥ ((A * B) *ᵥ x) = 0 := by
    rw [Matrix.mulVec_mulVec, ← mul_assoc, hA, zero_mul, Matrix.zero_mulVec]
  have e6 : B *ᵥ ((A * B) *ᵥ x) = 0 := by
    rw [Matrix.mulVec_mulVec, ← mul_assoc, ← hAB, mul_assoc, hB, mul_zero, Matrix.zero_mulVec]
  have hli : LinearIndependent F ![x, A *ᵥ x, B *ᵥ x, (A * B) *ᵥ x] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fin.sum_univ_four] at hc
    have hc' : c 0 • x + c 1 • (A *ᵥ x) + c 2 • (B *ᵥ x) + c 3 • ((A * B) *ᵥ x) = 0 := hc
    have hA' : c 0 • (A *ᵥ x) + c 2 • ((A * B) *ᵥ x) = 0 := by
      simpa only [Matrix.mulVec_add, Matrix.mulVec_smul, e1, e3, e5, smul_zero, add_zero,
        Matrix.mulVec_zero] using congrArg (A *ᵥ ·) hc'
    have hB' : c 0 • (B *ᵥ x) + c 1 • ((A * B) *ᵥ x) = 0 := by
      simpa only [Matrix.mulVec_add, Matrix.mulVec_smul, e2, e4, e6, smul_zero, add_zero,
        Matrix.mulVec_zero] using congrArg (B *ᵥ ·) hc'
    have hAB' : c 0 • ((A * B) *ᵥ x) = 0 := by
      simpa only [Matrix.mulVec_add, Matrix.mulVec_smul, e4, e6, smul_zero, add_zero,
        Matrix.mulVec_zero] using congrArg (B *ᵥ ·) hA'
    have h0 : c 0 = 0 := (smul_eq_zero.mp hAB').resolve_right hx
    rw [h0, zero_smul, zero_add] at hA' hB'
    have h2 : c 2 = 0 := (smul_eq_zero.mp hA').resolve_right hx
    have h1 : c 1 = 0 := (smul_eq_zero.mp hB').resolve_right hx
    rw [h0, h1, h2] at hc'
    simp only [zero_smul, zero_add] at hc'
    have h3 : c 3 = 0 := (smul_eq_zero.mp hc').resolve_right hx
    intro i
    fin_cases i
    exacts [h0, h1, h2, h3]
  have := hli.fintype_card_le_finrank
  rw [Fintype.card_fin, Module.finrank_fin_fun] at this
  omega

end

section

open scoped commutatorElement MatrixGroups
open Matrix
variable {K : Type} [Field K]

end

section

open scoped commutatorElement MatrixGroups
variable {F : Type*} [Field F]

theorem mul_comm_of_mul_eq_mul {a u v : Matrix (Fin 2) (Fin 2) F}
    (ha : ¬(a 0 1 = 0 ∧ a 1 0 = 0 ∧ a 0 0 = a 1 1)) (hu : u * a = a * u) (hv : v * a = a * v) :
    u * v = v * u := by
  have eu := fun i j => congrFun (congrFun hu i) j
  have ev := fun i j => congrFun (congrFun hv i) j
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at eu ev
  have u1 := eu 0 0
  have u2 := eu 0 1
  have u3 := eu 1 0
  have v1 := ev 0 0
  have v2 := ev 0 1
  have v3 := ev 1 0
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  by_cases hb : a 0 1 = 0
  · by_cases hg : a 1 0 = 0
    · have hd : a 0 0 ≠ a 1 1 := fun h => ha ⟨hb, hg, h⟩
      have hd' : a 0 0 - a 1 1 ≠ 0 := sub_ne_zero.2 hd
      have hq : u 0 1 = 0 := by
        have : u 0 1 * (a 0 0 - a 1 1) = 0 := by rw [hb] at u2; linear_combination -u2
        exact (mul_eq_zero.1 this).resolve_right hd'
      have hr : u 1 0 = 0 := by
        have : u 1 0 * (a 0 0 - a 1 1) = 0 := by rw [hg] at u3; linear_combination u3
        exact (mul_eq_zero.1 this).resolve_right hd'
      have hq' : v 0 1 = 0 := by
        have : v 0 1 * (a 0 0 - a 1 1) = 0 := by rw [hb] at v2; linear_combination -v2
        exact (mul_eq_zero.1 this).resolve_right hd'
      have hr' : v 1 0 = 0 := by
        have : v 1 0 * (a 0 0 - a 1 1) = 0 := by rw [hg] at v3; linear_combination v3
        exact (mul_eq_zero.1 this).resolve_right hd'
      fin_cases i <;> fin_cases j <;> simp [hq, hr, hq', hr'] <;> ring
    ·
      have hq : u 0 1 = 0 := by
        have : u 0 1 * a 1 0 = 0 := by rw [hb] at u1; linear_combination u1
        exact (mul_eq_zero.1 this).resolve_right hg
      have hq' : v 0 1 = 0 := by
        have : v 0 1 * a 1 0 = 0 := by rw [hb] at v1; linear_combination v1
        exact (mul_eq_zero.1 this).resolve_right hg
      have hs : u 1 1 = u 0 0 + u 1 0 * (a 1 1 - a 0 0) / a 1 0 := by
        field_simp
        linear_combination u3
      have hs' : v 1 1 = v 0 0 + v 1 0 * (a 1 1 - a 0 0) / a 1 0 := by
        field_simp
        linear_combination v3
      fin_cases i <;> fin_cases j <;> simp [hq, hq', hs, hs']
      all_goals ring
  · have hr : u 1 0 = u 0 1 * a 1 0 / a 0 1 := by
      field_simp
      linear_combination -u1
    have hr' : v 1 0 = v 0 1 * a 1 0 / a 0 1 := by
      field_simp
      linear_combination -v1
    have hs : u 1 1 = u 0 0 + u 0 1 * (a 1 1 - a 0 0) / a 0 1 := by
      field_simp
      linear_combination -u2
    have hs' : v 1 1 = v 0 0 + v 0 1 * (a 1 1 - a 0 0) / a 0 1 := by
      field_simp
      linear_combination -v2
    fin_cases i <;> fin_cases j <;> simp [hr, hr', hs, hs'] <;> field_simp <;> ring

end

section

open scoped commutatorElement Pointwise
open Matrix
variable {K : Type} [Field K]

theorem a2_one_add_mul_one_add {A S : Matrix (Fin 3) (Fin 3) K} (h : A * S = 0) :
    (1 + A) * (1 + S) = 1 + (A + S) := by
  rw [add_mul, mul_add, mul_add, one_mul, one_mul, mul_one, h, add_zero]
  abel

end

section

variable {E : Type} [Field E]

end

section

theorem bmDPS_conj_vecMulVec' {m : Type*} [Fintype m]
    (F : Type) [Field F] (A B : Matrix m m F) (u v : m → F) :
    A * Matrix.vecMulVec u v * B =
      Matrix.vecMulVec (Matrix.mulVec A u) (Matrix.mulVec (Matrix.transpose B) v) := by
  ext i k
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct]
  rw [Finset.sum_mul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [Matrix.transpose_apply]
  ring

lemma bmDPU_map_dotProduct {F : Type} [Field F] {ι : Type} [Fintype ι] (σ : F →+* F)
    (x y : ι → F) :
    σ (x ⬝ᵥ y) = (fun i => σ (x i)) ⬝ᵥ (fun i => σ (y i)) := by
  simp only [dotProduct]
  rw [map_sum]
  exact Finset.sum_congr rfl (fun i _ => by rw [map_mul])

theorem bmdual_dot_mulVec_conj {m n : Type*} [Fintype m] [Fintype n] {F : Type}
    [CommSemiring F] (M : Matrix m n F) (B : Matrix m m F) (a b : n → F) :
    dotProduct (Matrix.mulVec M a) (Matrix.mulVec B (Matrix.mulVec M b)) =
      dotProduct a (Matrix.mulVec (Matrix.transpose M * B * M) b) := by
  rw [Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec,
    ← Matrix.mul_assoc, ← Matrix.dotProduct_mulVec]

theorem bmdual_reindex_mulVec {m n : Type*} [Fintype m] [Fintype n] {F : Type}
    [Semiring F] (e : m ≃ n) (A : Matrix m m F) (v : n → F) :
    Matrix.mulVec (Matrix.reindex e e A) v = (Matrix.mulVec A (v ∘ e)) ∘ e.symm := by
  funext i
  show (∑ j : n, A (e.symm i) (e.symm j) * v j) =
    ∑ k : m, A (e.symm i) k * v (e k)
  have h := (Equiv.sum_comp e (fun j : n => A (e.symm i) (e.symm j) * v j)).symm
  simpa using h

theorem bmstm_reindex_mul {F : Type} [Field F] {N N' : Type} [Fintype N] [DecidableEq N]
    [Fintype N'] [DecidableEq N'] (σ : N ≃ N') (A B : Matrix N N F) :
    Matrix.reindex σ σ (A * B) = Matrix.reindex σ σ A * Matrix.reindex σ σ B := by
  change (Matrix.reindexAlgEquiv F F σ) (A * B) =
    (Matrix.reindexAlgEquiv F F σ) A * (Matrix.reindexAlgEquiv F F σ) B
  rw [map_mul]

theorem cM8_vec_eq_of_dotProduct_eq {K : Type} [Field K] {d : ℕ}
    {u v : Fin d → K} (h : ∀ x, x ⬝ᵥ u = x ⬝ᵥ v) : u = v := by
  funext i
  have := h (Pi.single i 1)
  simpa [single_one_dotProduct] using this

lemma cpG_mul_block {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F]
    (U V : Matrix ι ι F) (hUV : U * V = 1)
    (ε : Matrix ι ι F) (hε : ε * ε = ε)
    (hV : V * ε = ε * V) :
    (U * ε + (1 - ε)) * (V * ε + (1 - ε)) = 1 := by
  have hAC : (U * ε) * (V * ε) = ε := by
    calc (U * ε) * (V * ε)
        = U * (ε * (V * ε)) := by rw [Matrix.mul_assoc]
      _ = U * ((ε * V) * ε) := by rw [Matrix.mul_assoc]
      _ = U * ((V * ε) * ε) := by rw [← hV]
      _ = U * (V * (ε * ε)) := by rw [Matrix.mul_assoc]
      _ = U * (V * ε) := by rw [hε]
      _ = (U * V) * ε := by rw [Matrix.mul_assoc]
      _ = ε := by rw [hUV, Matrix.one_mul]
  have hAB : (U * ε) * (1 - ε) = 0 := by
    calc (U * ε) * (1 - ε)
        = U * (ε * (1 - ε)) := by rw [Matrix.mul_assoc]
      _ = U * (ε * 1 - ε * ε) := by rw [Matrix.mul_sub]
      _ = U * (ε - ε) := by rw [Matrix.mul_one, hε]
      _ = U * 0 := by rw [sub_self]
      _ = 0 := Matrix.mul_zero U
  have hBC : (1 - ε) * (V * ε) = 0 := by
    calc (1 - ε) * (V * ε)
        = ((1 - ε) * V) * ε := by rw [Matrix.mul_assoc]
      _ = (1 * V - ε * V) * ε := by rw [Matrix.sub_mul]
      _ = (V - V * ε) * ε := by rw [Matrix.one_mul, ← hV]
      _ = V * ε - (V * ε) * ε := by rw [Matrix.sub_mul]
      _ = V * ε - V * (ε * ε) := by rw [Matrix.mul_assoc]
      _ = V * ε - V * ε := by rw [hε]
      _ = 0 := sub_self _
  have hBB : (1 - ε) * (1 - ε) = 1 - ε := by
    calc (1 - ε) * (1 - ε)
        = (1 - ε) * 1 - (1 - ε) * ε := by rw [Matrix.mul_sub]
      _ = (1 - ε) - (1 * ε - ε * ε) := by rw [Matrix.mul_one, Matrix.sub_mul]
      _ = (1 - ε) - (ε - ε) := by rw [Matrix.one_mul, hε]
      _ = 1 - ε := by rw [sub_self, sub_zero]
  calc (U * ε + (1 - ε)) * (V * ε + (1 - ε))
      = (U * ε) * (V * ε) + (U * ε) * (1 - ε) +
          ((1 - ε) * (V * ε) + (1 - ε) * (1 - ε)) := by
        rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
    _ = ε + 0 + (0 + (1 - ε)) := by rw [hAC, hAB, hBC, hBB]
    _ = 1 := by abel

open Matrix in
theorem diagonal_mul_mul_diagonal {F : Type} [Field F] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (d d' : ι → F) (M : Matrix ι ι F) (x y : ι) :
    (diagonal d * M * diagonal d') x y = d x * M x y * d' y := by
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]

theorem elat_row_of_dual {m : ℕ} {K : Type} [Field K] (φ : (Fin m → K) →ₗ[K] K) :
    ∃ r : Fin m → K, ∀ x : Fin m → K, r ⬝ᵥ x = φ x := by
  refine ⟨fun j => φ (Pi.single j 1), fun x => ?_⟩
  have hx : x = ∑ j, x j • (Pi.single j (1 : K) : Fin m → K) := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hx]
  rw [map_sum]
  simp only [dotProduct, map_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem exists_ne_zero_dotProduct_eq_zero_pair {m : ℕ} {F : Type} [Field F]
    (hm : 3 ≤ m) (a a' : Fin m → F) :
    ∃ f : Fin m → F, f ≠ 0 ∧ f ⬝ᵥ a = 0 ∧ f ⬝ᵥ a' = 0 := by
  let L : (Fin m → F) →ₗ[F] (Fin 2 → F) :=
    { toFun := fun f => ![f ⬝ᵥ a, f ⬝ᵥ a']
      map_add' := fun f g => by
        ext i; fin_cases i <;> simp [add_dotProduct]
      map_smul' := fun c f => by
        ext i; fin_cases i <;> simp [smul_dotProduct] }
  have hlt : Module.finrank F (Fin 2 → F) < Module.finrank F (Fin m → F) := by
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    omega
  have hker : LinearMap.ker L ≠ ⊥ := L.ker_ne_bot_of_finrank_lt hlt
  obtain ⟨f, hf, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have h := LinearMap.mem_ker.mp hf
  refine ⟨f, hf0, ?_, ?_⟩
  · simpa [L] using congrFun h 0
  · simpa [L] using congrFun h 1

lemma fepome_conj_transpose_expansion {K : Type} [Field K] {m : ℕ} (σ : K →+* K)
    (A X B : Matrix (Fin m) (Fin m) K) :
    ((A * X * B).map σ).transpose =
      (B.map σ).transpose * (X.map σ).transpose * (A.map σ).transpose := by
  rw [Matrix.map_mul, Matrix.map_mul, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.mul_assoc]

lemma functional_dotProduct {K : Type*} [Field K] {n : ℕ}
    (f : (Fin n → K) →ₗ[K] K) (x ψ : Fin n → K)
    (hψ : ∀ j, ψ j = f (Pi.single j 1)) : f x = ψ ⬝ᵥ x := by
  rw [LinearMap.pi_apply_eq_sum_univ f x]
  simp only [dotProduct, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show (fun j => if i = j then (1 : K) else 0) = Pi.single i 1 from by
    funext j
    rw [Pi.single_apply]
    exact if_congr eq_comm rfl rfl]
  rw [← hψ i]
  exact mul_comm _ _

theorem gSpr_vecMul_eq_transpose_mulVec {n : ℕ} {F : Type} [Field F]
    (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F) (z : Fin n ⊕ Fin n → F) :
    Matrix.vecMul z A = Matrix.mulVec (Matrix.transpose A) z := by
  have h := Matrix.vecMul_transpose (A := Matrix.transpose A) z
  rwa [Matrix.transpose_transpose] at h

open Matrix in
lemma gbeAux_add_one_sub_mulVec {n : ℕ} {K : Type} [Field K]
    (e : Matrix (Fin n) (Fin n) K) (v : Fin n → K) :
    e *ᵥ v + (1 - e) *ᵥ v = v := by
  rw [← Matrix.add_mulVec, add_sub_cancel, Matrix.one_mulVec]

open Matrix in
lemma gbeAux_e_mulVec_one_sub {n : ℕ} {K : Type} [Field K]
    {e : Matrix (Fin n) (Fin n) K} (hee : e * e = e) (v : Fin n → K) :
    e *ᵥ ((1 - e) *ᵥ v) = 0 := by
  rw [Matrix.mulVec_mulVec]
  have h : e * (1 - e) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, hee, sub_self]
  rw [h, Matrix.zero_mulVec]

open Matrix in
lemma gbeAux_one_sub_mulVec_one_sub {n : ℕ} {K : Type} [Field K]
    {e : Matrix (Fin n) (Fin n) K} (he : e * e = e) (v : Fin n → K) :
    (1 - e) *ᵥ ((1 - e) *ᵥ v) = (1 - e) *ᵥ v := by
  rw [Matrix.mulVec_mulVec]
  have h : (1 - e) * (1 - e) = 1 - e := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, he]
    abel
  rw [h]

open scoped commutatorElement in
open Matrix in
theorem ggA6cs_exists_mulVec_ne_zero {K : Type} [Field K] {ι : Type} [Fintype ι]
    [DecidableEq ι] {M : Matrix ι ι K} (hM : M ≠ 0) :
    ∃ v : ι → K, M *ᵥ v ≠ 0 := by
  classical
  by_contra h
  push Not at h
  apply hM
  ext i j
  have h0 := congrFun (h (Pi.single j 1)) i
  simpa [Matrix.mulVec_single_one] using h0

lemma ggJSt1_map_pow {ι K L : Type} [Fintype ι] [DecidableEq ι] [Semiring K]
    [Semiring L] (φ : K →+* L) (M : Matrix ι ι K) (n : ℕ) :
    (M ^ n).map φ = (M.map φ) ^ n := by
  have h := map_pow (RingHom.mapMatrix φ) M n
  simpa only [RingHom.mapMatrix_apply] using h

theorem ggNSPosPF_smul_one_pow {K : Type} [Semiring K] {n : ℕ} (z : K) (k : ℕ) :
    (z • (1 : Matrix (Fin n) (Fin n) K)) ^ k = z ^ k • 1 := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, Matrix.smul_mul, Matrix.one_mul, smul_smul, pow_succ]

open scoped MatrixGroups in
open Matrix in
theorem kl3clc_map_mulVec {K Ω : Type*} [Field K] [Field Ω] (f : K →+* Ω) {ι : Type*} [Fintype ι]
    (M : Matrix ι ι K) (x : ι → K) :
    M.map f *ᵥ (fun i => f (x i)) = fun i => f ((M *ᵥ x) i) :=
  funext fun i => (RingHom.map_mulVec f M x i).symm

open scoped Matrix in
theorem lblk_exists_mulVec_ne_zero {K : Type} [Field K] {n : ℕ}
    {M : Matrix (Fin n) (Fin n) K} (hM : M ≠ 0) : ∃ v : Fin n → K, M *ᵥ v ≠ 0 := by
  by_contra h
  push Not at h
  apply hM
  ext i j
  have h1 := congrFun (h (Pi.single j 1)) i
  rw [Matrix.mulVec_single_one] at h1
  simpa using h1

open scoped MatrixGroups in
open Matrix in
theorem map_map_eq_of_unitary {Ω : Type} [Field Ω] {ν : ℕ} (φ : Ω →+* Ω)
    {N : Matrix (Fin ν) (Fin ν) Ω} (hN : (N.map φ)ᵀ * N = 1) : (N.map φ).map φ = N := by
  have h1 : N.map φ * Nᵀ = 1 := by
    have h := congrArg transpose (mul_eq_one_comm.1 hN)
    rwa [transpose_mul, transpose_transpose, transpose_one] at h
  have h2 : ((N.map φ).map φ)ᵀ * N.map φ = 1 := by
    have h := congrArg (fun X : Matrix (Fin ν) (Fin ν) Ω => X.map φ) hN
    simp only [Matrix.map_mul, transpose_map] at h
    rw [h, Matrix.map_one _ (map_zero φ) (map_one φ)]
  rw [← transpose_inj]
  calc ((N.map φ).map φ)ᵀ = ((N.map φ).map φ)ᵀ * (N.map φ * Nᵀ) := by rw [h1, Matrix.mul_one]
    _ = Nᵀ := by rw [← Matrix.mul_assoc, h2, Matrix.one_mul]

open Matrix in
theorem matrix_eq_one_of_mulVec {K : Type} [Field K] (M : Matrix (Fin 2) (Fin 2) K)
    (h : ∀ y : Fin 2 → K, M *ᵥ y = y) : M = 1 := by
  ext i j
  have hj := congrFun (h (Pi.single j 1)) i
  rw [Matrix.mulVec_single_one] at hj
  simpa [Matrix.one_apply, Pi.single_apply] using hj

theorem matrix_mul_comm_of_le_one {E : Type*} [CommRing E] {m : ℕ} (hm : m ≤ 1)
    (M N : Matrix (Fin m) (Fin m) E) : M * N = N * M := by
  have : Subsingleton (Fin m) := Fin.subsingleton_iff_le_one.2 hm
  ext i j
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_subsingleton _ i,
    Fintype.sum_subsingleton _ i, Subsingleton.elim j i, mul_comm]

open Matrix in
lemma mulVec_dotProduct_eq_dotProduct_transpose {n : ℕ} {K : Type} [Field K]
    (A : Matrix (Fin n) (Fin n) K) (u v : Fin n → K) :
    (A *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (Aᵀ *ᵥ v) := by
  have hA : v ᵥ* A = Aᵀ *ᵥ v := by
    simpa using Matrix.vecMul_transpose (Aᵀ) v
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, hA, dotProduct_comm]

open scoped Matrix in
theorem mulVec_map_comp {ι : Type} [Fintype ι] {K L : Type} [Field K] [Field L]
    (σ : K ≃+* L) (A : Matrix ι ι K) (v : ι → K) :
    A.map σ *ᵥ (fun i => σ (v i)) = fun i => σ ((A *ᵥ v) i) := by
  funext i
  exact (RingHom.map_mulVec σ.toRingHom A v i).symm

theorem p9uUMat_smul_pow {K : Type} [Field K] {n : ℕ} (c : K)
    (d : Matrix (Fin n) (Fin n) K) (k : ℕ) : (c • d) ^ k = c ^ k • d ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, pow_succ, pow_succ]
    rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_comm c (c ^ k)]

open Matrix in
lemma pow_three_eq_of_eigenvalue {L : Type} [Field L] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) L} {c p : L}
    (hA3 : A ^ 3 = c • (1 : Matrix (Fin n) (Fin n) L)) {x : Fin n → L} (hx : x ≠ 0)
    (hpx : A *ᵥ x = p • x) : p ^ 3 = c := by
  have hk : ∀ k : ℕ, A ^ k *ᵥ x = p ^ k • x := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ← Matrix.mulVec_mulVec, hpx, Matrix.mulVec_smul, ih, smul_smul, pow_succ']
  have h : A ^ 3 *ᵥ x = c • x := by rw [hA3, Matrix.smul_mulVec, Matrix.one_mulVec]
  have h2 : (p ^ 3 - c) • x = 0 := by
    rw [sub_smul, ← hk 3, h, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_right hx)

theorem pow_three_eq_one_of_sq_add_self_add_one {F : Type} [Field F]
    {M : Matrix (Fin 2) (Fin 2) F} (hM : M * M + M + 1 = 0) : M ^ 3 = 1 := by
  have : M ^ 3 - 1 = (M - 1) * (M * M + M + 1) := by noncomm_ring
  rwa [hM, mul_zero, sub_eq_zero] at this

lemma pslBTg4_dotProduct_smul {n : ℕ} {K : Type} [Field K] (c : K) (u w : Fin n → K) :
    u ⬝ᵥ (c • w) = c * (u ⬝ᵥ w) := by
  rw [dotProduct_comm u (c • w), smul_dotProduct, dotProduct_comm w u, smul_eq_mul]

theorem rckRPgb_matTransv_mul_zero {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F]
    {v a : ι → F} (ha : a ⬝ᵥ v = 0) (c d : F) :
    (c • Matrix.vecMulVec v a) * (d • Matrix.vecMulVec v a) = 0 := by
  rw [smul_mul_smul, Matrix.vecMulVec_mul_vecMulVec, ha]
  simp

theorem rckRPgc_one_add_smul_mul {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F]
    {N : Matrix ι ι F} (hN : N * N = 0) (a b : F) :
    (1 + a • N) * (1 + b • N) = 1 + (a + b) • N := by
  have h : (a • N) * (b • N) = 0 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hN, smul_zero]
  rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, Matrix.one_mul, h, add_zero, add_assoc,
    ← add_smul]

open Matrix in
theorem s16k_dot_add_smul {ι K : Type} [Fintype ι] [Field K]
    {M : Matrix ι ι K} {a b w : ι → K} (hww : w ⬝ᵥ (M *ᵥ w) = 0) (μ μ' : K) :
    (a + μ • w) ⬝ᵥ (M *ᵥ (b + μ' • w)) =
      a ⬝ᵥ (M *ᵥ b) + μ' * (a ⬝ᵥ (M *ᵥ w)) + μ * (w ⬝ᵥ (M *ᵥ b)) := by
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
    dotProduct_smul, smul_dotProduct, smul_eq_mul, hww]
  ring

open scoped Matrix in
lemma sDot_mulVec_left {n : ℕ} {F : Type} [Field F]
    (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F) (x y : (Fin n ⊕ Fin n) → F) :
    (A *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (Matrix.transpose A *ᵥ y) := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]

theorem slConj_submatrix_pow_equiv {F : Type} [Semiring F] {d d' : ℕ}
    (C : Matrix (Fin d) (Fin d) F) (e : Fin d ≃ Fin d') (m : ℕ) :
    (C.submatrix e.symm e.symm) ^ m = (C ^ m).submatrix e.symm e.symm := by
  induction m with
  | zero => rw [pow_zero, pow_zero, Matrix.submatrix_one_equiv e.symm]
  | succ m ih =>
    rw [pow_succ, ih, pow_succ,
      Matrix.submatrix_mul_equiv (C ^ m) C e.symm e.symm e.symm]

open Matrix in
theorem sum_ite_mulVec {n k : ℕ} {R : Type*} [CommRing R]
    (vals : Fin k → Fin n → R) (i : Fin k) :
    ∑ l, (if i = l then (1 : Matrix (Fin n) (Fin n) R) else 0) *ᵥ vals l = vals i := by
  rw [Finset.sum_eq_single i]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · intro h
    exact absurd (Finset.mem_univ i) h

theorem vecMulVec_mulVec_eq_dotProduct_smul {m : ℕ} (w l y : Fin m → ℤ) :
    (Matrix.vecMulVec w l).mulVec y = (l ⬝ᵥ y) • w := by
  funext i
  simp only [Matrix.mulVec, Matrix.vecMulVec, Matrix.of_apply, dotProduct, Pi.smul_apply,
    smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

open scoped commutatorElement MatrixGroups in
open Matrix in
lemma vecMul_eq_transpose_mulVec {d : ℕ} {F : Type} [Field F]
    (M : Matrix (Fin d) (Fin d) F) (y : Fin d → F) :
    y ᵥ* M = Mᵀ *ᵥ y := by
  conv_lhs => rw [← Matrix.transpose_transpose M]
  rw [Matrix.vecMul_transpose]

section

open Matrix
variable {F : Type*} [Field F] {r : ℕ}

theorem sub_one_mul_sub_one_comm_of_mul_comm {A B : Matrix (Fin r) (Fin r) F}
    (hAB : A * B = B * A) : (A - 1) * (B - 1) = (B - 1) * (A - 1) := by
  noncomm_ring [hAB]

end

section

open Matrix
variable {F : Type} [Field F] [CharP F 2]

omit [CharP F 2] in
theorem triple_apply (A X B : Matrix (Fin 2) (Fin 2) F) (i j : Fin 2) :
    (A * X * Bᵀ) i j = A i 0 * X 0 0 * B j 0 + A i 0 * X 0 1 * B j 1 +
      A i 1 * X 1 0 * B j 0 + A i 1 * X 1 1 * B j 1 := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
  ring

end

section

open Matrix
variable {F : Type} [Field F] {d : ℕ}

theorem sum_vecMulVec_col (X : Matrix (Fin d) (Fin d) F) :
    ∑ i, vecMulVec (fun m => X m i) (Pi.single i 1) = X := by
  ext m n
  simp [Matrix.sum_apply, vecMulVec_apply, Pi.single_apply]

end

section

open Matrix
variable {K : Type*} [Field K]

end

section

open Matrix
variable {K : Type*} [Field K] {n : ℕ}

theorem commute_conj_diagonal (P Q : Matrix (Fin n) (Fin n) K) (hPQ : P * Q = 1)
    (hQP : Q * P = 1) (A : Matrix (Fin n) (Fin n) K) (u : Fin n → K)
    (hAP : A * P = P * diagonal u) (a : Fin n → K) :
    (P * diagonal a * Q) * A = A * (P * diagonal a * Q) := by
  have hQA : Q * A = diagonal u * Q := by
    calc Q * A = Q * A * (P * Q) := by rw [hPQ, Matrix.mul_one]
      _ = Q * (A * P) * Q := by simp only [Matrix.mul_assoc]
      _ = Q * (P * diagonal u) * Q := by rw [hAP]
      _ = (Q * P) * diagonal u * Q := by simp only [Matrix.mul_assoc]
      _ = diagonal u * Q := by rw [hQP, Matrix.one_mul]
  calc (P * diagonal a * Q) * A = P * diagonal a * (Q * A) := by simp only [Matrix.mul_assoc]
    _ = P * (diagonal a * diagonal u) * Q := by rw [hQA]; simp only [Matrix.mul_assoc]
    _ = P * (diagonal u * diagonal a) * Q := by
        rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
        simp only [mul_comm]
    _ = (P * diagonal u) * diagonal a * Q := by simp only [Matrix.mul_assoc]
    _ = A * P * diagonal a * Q := by rw [hAP]
    _ = A * (P * diagonal a * Q) := by simp only [Matrix.mul_assoc]

theorem conj_diagonal_mul (P Q : Matrix (Fin n) (Fin n) K) (hQP : Q * P = 1)
    (a b : Fin n → K) :
    (P * diagonal a * Q) * (P * diagonal b * Q) = P * diagonal (fun j => a j * b j) * Q := by
  calc (P * diagonal a * Q) * (P * diagonal b * Q)
      = P * diagonal a * (Q * P) * diagonal b * Q := by simp only [Matrix.mul_assoc]
    _ = P * (diagonal a * diagonal b) * Q := by
        rw [hQP, Matrix.mul_one, ← Matrix.mul_assoc P]
    _ = P * diagonal (fun j => a j * b j) * Q := by rw [diagonal_mul_diagonal]

end

section

open Matrix
variable {K : Type} [Field K]

theorem dotProduct_mulVec_of_transpose_mul {A : Matrix (Fin 3) (Fin 3) K} (hA : Aᵀ * A = 1)
    (x y : Fin 3 → K) : (A *ᵥ x) ⬝ᵥ (A *ᵥ y) = x ⬝ᵥ y := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hA,
    Matrix.one_mulVec]

theorem eq_zero_of_mul_diagonal_eq {M : Matrix (Fin 4) (Fin 4) K} {v : Fin 4 → K}
    (hM : M * diagonal v = diagonal v * M) {i j : Fin 4} (hij : v i ≠ v j) : M i j = 0 := by
  have e := congrFun (congrFun hM i) j
  rw [mul_diagonal, diagonal_mul] at e
  have : M i j * (v j - v i) = 0 := by linear_combination e
  exact (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr (Ne.symm hij))

theorem mul_eq_of_mulVec_col {ι : Type*} [Fintype ι] {N A N' : Matrix ι ι K}
    (h : ∀ k, N *ᵥ (fun r => A r k) = A *ᵥ (fun s => N' s k)) : N * A = A * N' := by
  ext r k
  have := congrFun (h k) r
  simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using this

end

section

open Matrix
variable {K : Type} [Field K] [CharP K 2]

omit [CharP K 2] in
theorem mul_apply_sp (M N : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) K) (a b : Fin 2 ⊕ Fin 2) :
    (M * N) a b = M a (.inl 0) * N (.inl 0) b + M a (.inl 1) * N (.inl 1) b +
      M a (.inr 0) * N (.inr 0) b + M a (.inr 1) * N (.inr 1) b := by
  simp [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]
  ring

end

section

open Matrix
variable {K : Type} [Field K] {n : ℕ}

theorem map_mulVec_ringEquiv (σ : K ≃+* K) (M : Matrix (Fin n) (Fin n) K) (w : Fin n → K) :
    (fun i => σ ((M *ᵥ w) i)) = M.map σ *ᵥ fun i => σ (w i) :=
  funext fun i => RingHom.map_mulVec (σ : K →+* K) M w i

end

section

open Matrix
variable {k : Type} [Field k]

theorem apply_eq_zero_of_diagonal_comm {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → k}
    {M : Matrix ι ι k} (h : diagonal d * M = M * diagonal d) {i j : ι} (hij : d i ≠ d j) :
    M i j = 0 := by
  have e := congrFun (congrFun h i) j
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal] at e
  have : (d i - d j) * M i j = 0 := by linear_combination e
  exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hij)

end

section

open Matrix
variable {n : ℕ} {F : Type*} [Field F]

theorem mul_apply_of_offDiag_eq_zero {d x : Matrix (Fin n) (Fin n) F} (hd : ∀ i j, i ≠ j → d i j = 0)
    (i j : Fin n) : (d * x) i j = d i i * x i j ∧ (x * d) i j = x i j * d j j := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.mul_apply, Finset.sum_eq_single i (fun k _ hki => by rw [hd i k (Ne.symm hki), zero_mul])
      (fun h => absurd (Finset.mem_univ i) h)]
  · rw [Matrix.mul_apply, Finset.sum_eq_single j (fun k _ hkj => by rw [hd k j hkj, mul_zero])
      (fun h => absurd (Finset.mem_univ j) h)]

end

section

open Matrix
variable {n : ℕ} {F : Type} [Field F]

theorem burnsideB49_eq_one_of_mulVec {A : Matrix (Fin n) (Fin n) F}
    (h : ∀ v, A *ᵥ v = v) : A = 1 :=
  Matrix.ext_of_mulVec_single fun i => by rw [h, one_mulVec]

end

section

open Matrix
variable {r : ℕ} {K : Type} [Field K]

lemma mulVec_mulVec_eq {a : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) K} {d : K}
    (hd : a * a = d • 1) (y : Fin r ⊕ Fin r → K) : a *ᵥ (a *ᵥ y) = d • y := by
  rw [Matrix.mulVec_mulVec, hd, Matrix.smul_mulVec, Matrix.one_mulVec]

end

section

open Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [Field K]

omit [DecidableEq ι] in
theorem vecMulVec_mulVec_field (u v w : ι → K) :
    Matrix.vecMulVec u v *ᵥ w = (v ⬝ᵥ w) • u := by
  ext i
  simp [Matrix.mulVec, dotProduct, Matrix.vecMulVec, Finset.mul_sum, mul_comm, mul_left_comm]

end

section

open Matrix
variable {ι : Type} {K : Type} [Fintype ι] [DecidableEq ι] [Field K]

omit [DecidableEq ι] in
theorem s16k_dot_add_smul_eq {M : Matrix ι ι K} {a b w : ι → K}
    (hww : w ⬝ᵥ (M *ᵥ w) = 0) (haw : a ⬝ᵥ (M *ᵥ w) = 0) (hwb : w ⬝ᵥ (M *ᵥ b) = 0)
    (μ μ' : K) : (a + μ • w) ⬝ᵥ (M *ᵥ (b + μ' • w)) = a ⬝ᵥ (M *ᵥ b) := by
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
    dotProduct_smul, smul_dotProduct, smul_eq_mul, hww, haw, hwb]
  ring

end

section

open scoped Matrix
variable {K : Type} [Field K] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem matrix_eq_of_mulVec_eq' (A B : Matrix ι ι K) (h : ∀ x, A *ᵥ x = B *ᵥ x) :
    A = B := by
  ext i j
  have := congrFun (h (Pi.single j 1)) i
  simpa [Matrix.mulVec_single_one] using this

end

section

open scoped MatrixGroups
open Matrix
variable {K : Type} [Field K]

theorem exists_eq_smul_add_smul {a M : Matrix (Fin 2) (Fin 2) K}
    (ha : ∀ c : K, a ≠ c • (1 : Matrix (Fin 2) (Fin 2) K)) (h : M * a = a * M) :
    ∃ α β : K, M = α • (1 : Matrix (Fin 2) (Fin 2) K) + β • a := by
  obtain ⟨p, q, r, s, rfl⟩ : ∃ p q r s : K, a = !![p, q; r, s] :=
    ⟨_, _, _, _, Matrix.eta_fin_two a⟩
  obtain ⟨x, y, z, w, rfl⟩ : ∃ x y z w : K, M = !![x, y; z, w] :=
    ⟨_, _, _, _, Matrix.eta_fin_two M⟩
  have h11 := congrFun (congrFun h 0) 0
  have h12 := congrFun (congrFun h 0) 1
  have h21 := congrFun (congrFun h 1) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h11 h12 h21
  by_cases hq : q = 0
  · by_cases hr : r = 0
    · have hps : p - s ≠ 0 := by
        intro hps
        apply ha p
        ext i j
        fin_cases i <;> fin_cases j <;> simp [hq, hr, sub_eq_zero.mp hps]
      have hy : y = 0 := by
        have : y * (s - p) = 0 := by rw [hq] at h12; linear_combination h12
        rcases mul_eq_zero.mp this with h | h
        · exact h
        · exact absurd (by linear_combination -h) hps
      have hz : z = 0 := by
        have : z * (p - s) = 0 := by rw [hr] at h21; linear_combination h21
        exact (mul_eq_zero.mp this).resolve_right hps
      refine ⟨x - (x - w) / (p - s) * p, (x - w) / (p - s), ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hq, hr, hy, hz]
      · field_simp
        ring
    · have hy : y = 0 := by
        have : y * r = 0 := by rw [hq] at h11; linear_combination h11
        exact (mul_eq_zero.mp this).resolve_right hr
      refine ⟨x - z / r * p, z / r, ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hq, hy]
      · field_simp
      · field_simp
        linear_combination h21
  · refine ⟨x - y / q * p, y / q, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp
    · field_simp
    · field_simp
      linear_combination -h11
    · field_simp
      linear_combination -h12

theorem pow_eq_of_sub_one_sq {U : Matrix (Fin 2) (Fin 2) K} (hN : (U - 1) * (U - 1) = 0)
    (m : ℕ) : U ^ m = 1 + (m : K) • (U - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hNU : (U - 1) * U = U - 1 := by
      calc (U - 1) * U = (U - 1) * (U - 1) + (U - 1) := by noncomm_ring
        _ = U - 1 := by rw [hN, zero_add]
    rw [pow_succ, ih, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, hNU, Nat.cast_succ]
    module

end

section

open scoped MatrixGroups
open Matrix
variable {K : Type} [Field K] [Finite K] [CharP K 2]

omit [Finite K] [CharP K 2] in
theorem kd_conj_cancel {A B E : Matrix (Fin 3) (Fin 3) K} (hBA : B * A = 1) :
    B * (A * E * B) * A = E := by
  rw [show B * (A * E * B) * A = B * A * E * (B * A) by simp only [Matrix.mul_assoc], hBA,
    Matrix.one_mul, Matrix.mul_one]

end

section

open scoped commutatorElement
open Matrix
variable {F : Type*} [Field F]

theorem uc22p22l_commute_mem_span {A B : Matrix (Fin 2) (Fin 2) F}
    (hA : ∀ a : F, A ≠ a • (1 : Matrix (Fin 2) (Fin 2) F)) (hAB : A * B = B * A) :
    ∃ α β : F, B = α • (1 : Matrix (Fin 2) (Fin 2) F) + β • A := by
  have h00 := congrFun (congrFun hAB 0) 0
  have h01 := congrFun (congrFun hAB 0) 1
  have h10 := congrFun (congrFun hAB 1) 0
  have h11 := congrFun (congrFun hAB 1) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at h00 h01 h10 h11
  by_cases hb : A 0 1 = 0
  · by_cases hc : A 1 0 = 0
    · have hd : A 0 0 - A 1 1 ≠ 0 := by
        intro h
        apply hA (A 0 0)
        ext i j; fin_cases i <;> fin_cases j <;> simp [hb, hc]
        linear_combination -h
      refine ⟨B 0 0 - (B 0 0 - B 1 1) / (A 0 0 - A 1 1) * A 0 0,
        (B 0 0 - B 1 1) / (A 0 0 - A 1 1), ?_⟩
      have hB01 : B 0 1 = 0 := by
        rw [hb] at h01
        have : B 0 1 * (A 0 0 - A 1 1) = 0 := by linear_combination h01
        simpa [hd] using this
      have hB10 : B 1 0 = 0 := by
        rw [hc] at h10
        have : B 1 0 * (A 0 0 - A 1 1) = 0 := by linear_combination -h10
        simpa [hd] using this
      ext i j; fin_cases i <;> fin_cases j <;> simp [hb, hc, hB01, hB10]; field_simp; ring
    · have hf : B 0 1 = 0 := by
        rw [hb] at h00
        have : B 0 1 * A 1 0 = 0 := by linear_combination -h00
        simpa [hc] using this
      refine ⟨B 0 0 - B 1 0 / A 1 0 * A 0 0, B 1 0 / A 1 0, ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;> simp [hb, hf] <;> field_simp
      linear_combination -h10
  · refine ⟨B 0 0 - B 0 1 / A 0 1 * A 0 0, B 0 1 / A 0 1, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> field_simp
    · linear_combination h00
    · linear_combination h01

end

section

open scoped commutatorElement
open Matrix
variable {K : Type} [Field K]

theorem conj_commute' {Na Na' Nb Nb' B Za Zb Z : Matrix (Fin 2) (Fin 2) K}
    (ha : Na' * Na = 1) (hb : Nb' * Nb = 1) (hZa : Na * Za * Na' = Z) (hZb : Nb * Zb * Nb' = Z)
    (hB : B * Zb = Za * B) : Na * B * Nb' * Z = Z * (Na * B * Nb') := by
  calc Na * B * Nb' * Z = Na * B * Nb' * (Nb * Zb * Nb') := by rw [hZb]
    _ = Na * B * (Nb' * Nb) * Zb * Nb' := by simp only [Matrix.mul_assoc]
    _ = Na * (B * Zb) * Nb' := by rw [hb, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = Na * (Za * B) * Nb' := by rw [hB]
    _ = Na * Za * (Na' * Na) * B * Nb' := by rw [ha, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = (Na * Za * Na') * (Na * B * Nb') := by simp only [Matrix.mul_assoc]
    _ = Z * (Na * B * Nb') := by rw [hZa]

theorem mat_eq_of_mulVec {A B : Matrix (Fin 6) (Fin 6) K}
    (h : ∀ v : Fin 6 → K, A *ᵥ v = B *ᵥ v) : A = B :=
  Matrix.ext_iff_mulVec.2 h

theorem mul_conj_mul {A B N N' L R : Matrix (Fin 2) (Fin 2) K} (h : N' * N = 1) :
    L * (A * B) * R = L * A * N' * (N * B * R) := by
  rw [show A * B = A * (N' * N) * B by rw [h, Matrix.mul_one]]
  simp only [Matrix.mul_assoc]

theorem one_ne_neg_one_mat (h2 : (2 : K) ≠ 0) : (1 : Matrix (Fin 2) (Fin 2) K) ≠ -1 := by
  intro h
  have := congrFun (congrFun h 0) 0
  simp only [one_apply_eq, Matrix.neg_apply] at this
  exact h2 (by linear_combination this)

end

section

variable {F : Type*} [Field F] {n : ℕ}

theorem mul_comm_of_sub_one_mul {A B : Matrix (Fin n) (Fin n) F}
    (h1 : (A - 1) * (B - 1) = 0) (h2 : (B - 1) * (A - 1) = 0) : A * B = B * A := by
  have e : A * B - B * A = (A - 1) * (B - 1) - (B - 1) * (A - 1) := by noncomm_ring
  rw [h1, h2, sub_zero] at e
  exact sub_eq_zero.1 e

end

end

end CFSG

end

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo.Inputs1719.TenFive
open Matrix
variable {r : ℕ} {K : Type} [Field K]

public lemma isSquare_of_eigen {a : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) K} {d : K}
    (hd : a * a = d • 1) {y : Fin r ⊕ Fin r → K} (hy : y ≠ 0) (c : K)
    (h : a *ᵥ y = c • y) : IsSquare d := by
  have h1 : d • y = (c * c) • y := by
    rw [← mulVec_mulVec_eq hd y, h, Matrix.mulVec_smul, h, smul_smul]
  have h2 : (d - c * c) • y = 0 := by rw [sub_smul, h1, sub_self]
  have h3 : d - c * c = 0 := (smul_eq_zero.mp h2).resolve_right hy
  exact ⟨c, by rw [← sub_eq_zero]; exact h3⟩

end CFSG.LocalAnalysis.UniquenessCase.PartTwo.Inputs1719.TenFive

namespace CFSG.HardMathSupport.C14Cl
open CFSG
open Matrix

public theorem cO1_mat_eq_of_dotProduct_eq {K : Type} [Field K] {d : ℕ}
    {M N : Matrix (Fin d) (Fin d) K}
    (h : ∀ x y, x ⬝ᵥ (M *ᵥ y) = x ⬝ᵥ (N *ᵥ y)) : M = N := by
  apply matrix_eq_of_mulVec_eq
  intro y
  apply cM8_vec_eq_of_dotProduct_eq
  intro x
  exact h x y

end CFSG.HardMathSupport.C14Cl

namespace CFSG.StandardType.ClassicalPosition

public lemma bmDPU_vecMul_Utranspose_apply {F : Type} [Field F] {n r : ℕ} (σ : F ≃+* F)
    (U : Matrix (Fin n) (Fin r) F) (v : Fin r → F) (i : Fin n) :
    Matrix.vecMul (fun i => σ (v i)) (Matrix.transpose (U.map σ.toRingHom)) i =
      σ (Matrix.mulVec U v i) := by
  simp only [Matrix.vecMul, Matrix.mulVec, Matrix.transpose_apply, Matrix.map_apply]
  rw [show σ ((fun j => U i j) ⬝ᵥ v) = (fun j => σ (U i j)) ⬝ᵥ (fun j => σ (v j)) from
    bmDPU_map_dotProduct σ.toRingHom _ _]
  rw [dotProduct_comm]
  rfl

end CFSG.StandardType.ClassicalPosition

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open Matrix

public theorem eq_cob_of_foxCert {n k m : ℕ} {R : Type*} [CommRing R]
    (A : Fin k → Matrix (Fin n) (Fin n) R)
    (D : Fin m → Fin k → Matrix (Fin n) (Fin n) R) (P : Fin k → Matrix (Fin n) (Fin n) R)
    (C : Fin k → Fin m → Matrix (Fin n) (Fin n) R)
    (hcert : ∀ j l, (if j = l then 1 else 0) - (A j - 1) * P l = ∑ r, C j r * D r l)
    {v : Fin k → Fin n → R} (hv : ∀ r, ∑ l, D r l *ᵥ v l = 0) (j : Fin k) :
    v j = A j *ᵥ (∑ l, P l *ᵥ v l) - ∑ l, P l *ᵥ v l := by
  have h1 : ∑ l, ((if j = l then 1 else 0) - (A j - 1) * P l) *ᵥ v l = 0 := by
    simp_rw [hcert, sum_mulVec, ← mulVec_mulVec]
    rw [Finset.sum_comm]
    simp_rw [← mulVec_sum, hv, mulVec_zero, Finset.sum_const_zero]
  have h2 : ∑ l, ((if j = l then 1 else 0) - (A j - 1) * P l) *ᵥ v l =
      v j - (A j *ᵥ (∑ l, P l *ᵥ v l) - ∑ l, P l *ᵥ v l) := by
    simp_rw [sub_mulVec, Finset.sum_sub_distrib, sum_ite_mulVec, ← mulVec_mulVec,
      ← mulVec_sum, sub_mulVec, one_mulVec]
  rw [h2] at h1
  exact sub_eq_zero.mp h1

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo.Inputs1719.TenFive
open Matrix
variable {r : ℕ} {K : Type} [Field K]

public lemma notMem_span_singleton_of_nonsquare {a : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) K}
    {d : K} (hd : a * a = d • 1) (hdsq : ¬ IsSquare d) {y : Fin r ⊕ Fin r → K}
    (hy : y ≠ 0) : a *ᵥ y ∉ Submodule.span K {y} := by
  intro h
  rw [Submodule.mem_span_singleton] at h
  obtain ⟨c, hc⟩ := h
  exact hdsq (isSquare_of_eigen hd hy c hc.symm)

end CFSG.LocalAnalysis.UniquenessCase.PartTwo.Inputs1719.TenFive

namespace CFSG.StandardType.ClassicalPosition

public lemma bmDPU_vecMul_Utranspose {F : Type} [Field F] {n r : ℕ} (σ : F ≃+* F)
    (U : Matrix (Fin n) (Fin r) F) (v : Fin r → F) :
    Matrix.vecMul (fun i => σ (v i)) (Matrix.transpose (U.map σ.toRingHom)) =
      fun i => σ (Matrix.mulVec U v i) := by
  funext i
  exact bmDPU_vecMul_Utranspose_apply σ U v i

end CFSG.StandardType.ClassicalPosition
