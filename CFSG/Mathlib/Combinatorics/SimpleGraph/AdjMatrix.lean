module

public import Mathlib.Algebra.AffineMonoid.UniqueSums
public import Mathlib.Algebra.CharP.CharAndCard
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.RingTheory.TotallySplit
public import Mathlib.Tactic.NoncommRing
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Fin.Basic
public import Init.Data.Int.Basic
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.Nat.Basic
public import Init.Data.Nat.Lemmas
public import Init.Data.NeZero
public import Init.Data.Sum.Basic
public import Init.Data.Zero
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.SimpLemmas
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.LinearAlgebra.Eigenspace.Zero
public import Mathlib.LinearAlgebra.Matrix.CharP
public import Mathlib.RingTheory.Coalgebra.IsFrobenius
public import Mathlib.RingTheory.HopfAlgebra.Basic

/-!
# Supplementary lemmas for `Mathlib.Combinatorics.SimpleGraph.AdjMatrix`

Lemmas about notions from `Mathlib.Combinatorics.SimpleGraph.AdjMatrix` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem add_self_matrix {F : Type} [Field F] [CharP F 2] (M : Matrix (Fin 3) (Fin 3) F) :
    M + M = 0 := by
  ext i j
  exact CharTwo.add_self_eq_zero (M i j)

theorem apply_eq_of_pow_three_eq_one {F : Type} [Field F] {σ : F ≃+* F} (hσ : orderOf σ = 3)
    {ω : F} (hω : ω ^ 3 = 1) : σ ω = ω := by
  have h3 : σ ^ 3 = 1 := by rw [← hσ]; exact pow_orderOf_eq_one σ
  have hσ3 : σ (σ (σ ω)) = ω := by
    have := congrArg (fun τ : F ≃+* F => τ ω) h3
    simpa [pow_succ, RingAut.mul_apply] using this
  have hω' : (σ ω) ^ 3 = 1 := by rw [← map_pow, hω, map_one]
  by_cases h1 : ω = 1
  · rw [h1, map_one]
  have hsum : ω ^ 2 + ω + 1 = 0 := by
    have : (ω - 1) * (ω ^ 2 + ω + 1) = 0 := by linear_combination hω
    rcases mul_eq_zero.1 this with h | h
    · exact absurd (sub_eq_zero.1 h) h1
    · exact h
  have hfac : (σ ω - ω) * (σ ω - ω ^ 2) * (σ ω - 1) = 0 := by
    linear_combination hω' + (σ ω - σ ω ^ 2) * hsum + (σ ω - 1) * hω
  have hω0 : ω ≠ 0 := by
    rintro rfl
    norm_num at hω
  rcases mul_eq_zero.1 hfac with h | h
  · rcases mul_eq_zero.1 h with h | h
    · exact sub_eq_zero.1 h
    · exfalso
      have h2 : σ ω = ω ^ 2 := sub_eq_zero.1 h
      have h4 : σ (σ ω) = ω := by
        rw [h2, map_pow, h2]
        linear_combination ω * hω
      rw [h4, h2] at hσ3
      have : ω * (ω - 1) = 0 := by linear_combination hσ3
      rcases mul_eq_zero.1 this with h | h
      · exact hω0 h
      · exact h1 (sub_eq_zero.1 h)
  · exfalso
    have h2 : σ ω = 1 := sub_eq_zero.1 h
    exact h1 (σ.injective (h2.trans (map_one σ).symm))

theorem exists_sigma_ne_self {K : Type} [Field K] {σ : K ≃+* K} (hσ : orderOf σ = 3) :
    ∃ x : K, σ x ≠ x := by
  by_contra h
  push Not at h
  have h1 : σ = 1 := RingEquiv.ext fun x => by simpa using h x
  rw [h1, orderOf_one] at hσ
  norm_num at hσ

theorem matrix_add_self {F : Type} [Field F] [CharP F 2]
    (A : Matrix (Fin 2) (Fin 2) F) : A + A = 0 := by
  ext i j
  simp [CharTwo.add_self_eq_zero]

open Polynomial in
theorem pow_three_eq_one_of_pow_three_pow {K : Type} [Field K] [CharP K 3]
    (A : Matrix (Fin 3) (Fin 3) K) (k : ℕ) (hA : A ^ (3 ^ k) = 1) : A ^ 3 = 1 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h1 : (X - 1 : K[X]) ^ (3 ^ k) = X ^ (3 ^ k) - 1 := by
    simpa using sub_pow_char_pow (R := K[X]) (p := 3) (X : K[X]) 1 k
  have h2 : (X - 1 : K[X]) ^ 3 = X ^ 3 - 1 := by
    simpa using sub_pow_char (R := K[X]) (p := 3) (X : K[X]) 1
  have hN : (A - 1) ^ (3 ^ k) = 0 := by
    have := congrArg (Polynomial.aeval A) h1
    simpa [hA, map_pow, map_sub] using this
  have hcp : (A - 1).charpoly = X ^ 3 := by
    have h := Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent ⟨3 ^ k, hN⟩
    rw [Fintype.card_fin] at h
    exact sub_eq_zero.mp (IsNilpotent.eq_zero h)
  have hN3 : (A - 1) ^ 3 = 0 := by
    have := Matrix.aeval_self_charpoly (A - 1)
    rw [hcp] at this
    simpa using this
  have := congrArg (Polynomial.aeval A) h2
  simp only [map_pow, map_sub, aeval_X, map_one] at this
  rw [hN3] at this
  exact sub_eq_zero.mp this.symm

theorem ringAut_eq_one {K : Type} [Field K] {p : ℕ} (hp : p.Prime)
    (hK : Nat.card K = p) (σ : K ≃+* K) : σ = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have : Finite K := Nat.finite_of_card_ne_zero (by rw [hK]; exact hp.ne_zero)
  have : Fintype K := Fintype.ofFinite K
  have hK' : Fintype.card K = p := by rw [← Nat.card_eq_fintype_card, hK]
  have : CharP K p := charP_of_card_eq_prime hK'
  have hbij := ZMod.castHom_bijective K hK'
  have hcomp : (σ : K →+* K).comp (ZMod.castHom (dvd_refl p) K) = ZMod.castHom (dvd_refl p) K :=
    Subsingleton.elim _ _
  ext x
  obtain ⟨y, rfl⟩ := hbij.2 x
  exact RingHom.congr_fun hcomp y

theorem ringEquiv_eq_one_of_prime_card {F : Type} [Field F] [Finite F]
    (hp : (Nat.card F).Prime) (σ : F ≃+* F) : σ = 1 := by
  have := Fintype.ofFinite F
  have hc : Fintype.card F = Nat.card F := Nat.card_eq_fintype_card.symm
  let e : F ≃+* ZMod (Nat.card F) := (ZMod.ringEquivOfPrime F hp hc).symm
  have h1 : (e.toRingHom.comp (σ.toRingHom.comp e.symm.toRingHom)) = RingHom.id _ :=
    RingHom.ext_zmod _ _
  ext x
  have h2 := congrArg (fun f : ZMod (Nat.card F) →+* ZMod (Nat.card F) => f (e x)) h1
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
    RingEquiv.symm_apply_apply, RingHom.id_apply] at h2
  exact e.injective h2

theorem sl2_matrix_pow_five {F : Type} [Field F] [CharP F 2] {ω : F} (hω : ω ^ 2 + ω + 1 = 0) :
    (!![1 + ω, 1; ω, 1] : Matrix (Fin 2) (Fin 2) F) ^ 5 = 1 := by
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  set A : Matrix (Fin 2) (Fin 2) F := !![1 + ω, 1; ω, 1] with hA
  have A2 : A * A = !![0, ω; ω + 1, ω + 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hA, Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination hω + ω * h2
    · linear_combination h2
    · linear_combination hω - h2
  have A4 : (A * A) * (A * A) = !![1, 1; ω, ω + 1] := by
    rw [A2]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination hω - h2
    · linear_combination hω - h2
    · linear_combination hω
    · linear_combination (ω ^ 2 + ω) * h2
  have A5 : (!![1, 1; ω, ω + 1] : Matrix (Fin 2) (Fin 2) F) * A = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hA, Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination ω * h2
    · linear_combination h2
    · linear_combination (ω + ω ^ 2) * h2
    · linear_combination ω * h2
  calc A ^ 5 = (A * A) * (A * A) * A := by noncomm_ring
    _ = 1 := by rw [A4, A5]

theorem sub_one_mul_self {K : Type} [Field K] [CharP K 2]
    {G : Matrix (Fin 2) (Fin 2) K} (h : G * G = 1) : (G - 1) * (G - 1) = 0 := by
  have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
  have e00 : G 0 0 * G 0 0 + G 0 1 * G 1 0 = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun h 0) 0
  have e01 : G 0 0 * G 0 1 + G 0 1 * G 1 1 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun h 0) 1
  have e10 : G 1 0 * G 0 0 + G 1 1 * G 1 0 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun h 1) 0
  have e11 : G 1 0 * G 0 1 + G 1 1 * G 1 1 = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun h 1) 1
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.one_apply]
  · linear_combination e00 + (1 - G 0 0) * h2
  · linear_combination e01 - (G 0 1) * h2
  · linear_combination e10 - (G 1 0) * h2
  · linear_combination e11 + (1 - G 1 1) * h2

section

open Matrix
variable {K : Type} [Field K] [CharP K 2]

theorem neg_one_matrix {ι : Type*} [Fintype ι] [DecidableEq ι] :
    (-1 : Matrix ι ι K) = 1 := by
  ext a b
  rw [Matrix.neg_apply, CharTwo.neg_eq]

end

section

open Matrix
variable {n : ℕ} {K : Type} [Field K]

theorem sl_add_self [CharP K 2] (M : Matrix (Fin n) (Fin n) K) : M + M = 0 := by
  ext i j
  simp [CharTwo.add_self_eq_zero]

end

section

open Matrix Module
variable {F : Type} [Field F]

theorem ringAut_apply_three {σ : F ≃+* F} (hσ : orderOf σ = 3) (x : F) : σ (σ (σ x)) = x := by
  have h := congrArg (fun τ : F ≃+* F => τ x) (pow_orderOf_eq_one σ)
  rw [hσ] at h
  simpa [pow_succ] using h

end

section

open Subgroup
variable {F : Type*} [Field F] [CharP F 2]

theorem mul_self_eq_one_of_mul_self_eq {A : Matrix (Fin 2) (Fin 2) F} {t : F}
    (hsq : A * A = t • A + 1) (h4 : A * A * (A * A) = 1) : A * A = 1 := by
  have htt : t + t = 0 := CharTwo.add_self_eq_zero t
  have hexp : A * A * (A * A) = t ^ 2 • (A * A) + 1 := by
    calc A * A * (A * A) = (t • A + 1) * (t • A + 1) := by rw [hsq]
      _ = t ^ 2 • (A * A) + (t + t) • A + 1 := by
          simp only [add_mul, mul_add, smul_mul_smul_comm, one_mul, mul_one]
          module
      _ = t ^ 2 • (A * A) + 1 := by rw [htt, zero_smul, add_zero]
  have hz : t ^ 2 • (A * A) = 0 := add_eq_right.1 (hexp.symm.trans h4)
  have hAA : A * A ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at h4
    exact zero_ne_one h4
  have ht0 : t = 0 := by
    rcases smul_eq_zero.1 hz with h | h
    · exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h
    · exact absurd h hAA
  rw [hsq, ht0, zero_smul, zero_add]

end

section

open Subgroup
variable {F : Type} [Field F]

theorem sigma_sigma (σ : F ≃+* F) (hσ : orderOf σ = 2) (x : F) : σ (σ x) = x := by
  have h1 : σ ^ 2 = 1 := by rw [← hσ]; exact pow_orderOf_eq_one σ
  have := congrArg (fun τ : F ≃+* F => τ x) h1
  simpa [pow_two] using this

end

section

open scoped MatrixGroups
open Matrix
variable {F : Type} [Field F]

theorem lag_neg_eq [CharP F 2] {ι κ : Type*} (M : Matrix ι κ F) : -M = M := by
  ext a b
  rw [Matrix.neg_apply, CharTwo.neg_eq]

end

section

open scoped MatrixGroups Matrix
variable {K : Type} [Field K] [CharP K 2]

theorem matrix_add_self_char_two {m n : Type*} (B : Matrix m n K) : B + B = 0 := by
  ext i j
  simp [CharTwo.add_self_eq_zero]

end

section

variable {F : Type*} [Field F]

theorem sigma_cube {σ : F ≃+* F} (hσ : orderOf σ = 3) (x : F) : σ (σ (σ x)) = x := by
  have h : σ ^ 3 = 1 := hσ ▸ pow_orderOf_eq_one σ
  have := congrArg (fun f : F ≃+* F => f x) h
  simpa [pow_succ, RingAut.mul_apply] using this

end

section

open Matrix in
theorem J_mulVec_single {n : ℕ} {F : Type} [Field F] [CharP F 2] (b : Fin n ⊕ Fin n) :
    (fromBlocks 0 1 (-1) 0 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F) *ᵥ Pi.single b 1 =
      Pi.single b.swap 1 := by
  ext k
  rcases b with i | i <;> rcases k with k | k <;>
    simp [Matrix.mulVec, dotProduct, Pi.single_apply, Matrix.fromBlocks, Matrix.one_apply, CharTwo.neg_eq, eq_comm]

theorem jMat_mul_self {n : ℕ} {F : Type} [Field F] [CharP F 2] :
    (Matrix.fromBlocks 0 1 (-1) 0 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F) *
      Matrix.fromBlocks 0 1 (-1) 0 = 1 := by
  rw [Matrix.fromBlocks_multiply]
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.one_apply, CharTwo.neg_eq]

theorem matrix_add_self_eq_zero {K : Type*} [Field K] [CharP K 2] {m : ℕ}
    (X : Matrix (Fin m) (Fin m) K) : X + X = 0 := by
  ext i j
  exact CharTwo.add_self_eq_zero (X i j)

theorem matrix_pow_p_eq_one_of_pow_prime_pow {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
    [CharP K p] (hp3 : 3 ≤ p) (M : Matrix (Fin 3) (Fin 3) K) (k : ℕ)
    (hMk : M ^ (p ^ k) = 1) : M ^ p = 1 := by
  have hN : (M - 1) ^ (p ^ k) = 0 := by
    rw [sub_pow_char_pow_of_commute p k (Commute.one_right M), hMk, one_pow, sub_self]
  have hnil : IsNilpotent (M - 1) := ⟨p ^ k, hN⟩
  have hnil' : IsNilpotent (Matrix.toLin' (M - 1)) := (Matrix.isNilpotent_mulVecLin_iff _).2 hnil
  have hch := IsNilpotent.charpoly_eq_X_pow_finrank hnil'
  have hca := LinearMap.aeval_self_charpoly (Matrix.toLin' (M - 1))
  rw [hch] at hca
  have hfr : Module.finrank K (Fin 3 → K) = 3 := by simp
  rw [hfr] at hca
  simp only [map_pow, Polynomial.aeval_X] at hca
  have h3 : (M - 1) ^ 3 = 0 := by
    have h1 : Matrix.toLinAlgEquiv' (R := K) ((M - 1) ^ 3) = 0 := by
      rw [map_pow]
      exact hca
    exact (map_eq_zero_iff _ (Matrix.toLinAlgEquiv' (R := K)).injective).1 h1
  have hNp : (M - 1) ^ p = 0 := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hp3
    rw [pow_add, h3, zero_mul]
  have hMp : M ^ p = 1 := by
    have h1 : (M - 1 + 1) ^ p = (M - 1) ^ p + 1 ^ p :=
      add_pow_char_of_commute p (Commute.one_right _)
    rw [sub_add_cancel, hNp, one_pow, zero_add] at h1
    exact h1
  exact hMp

lemma pbr_neg_one_matrix_eq_one {ι F : Type} [DecidableEq ι] [Field F] [CharP F 2] :
    (-1 : Matrix ι ι F) = 1 := by
  ext i j
  rw [Matrix.neg_apply, CharTwo.neg_eq]

theorem rckRPdp_J_mul_self {F : Type} [Field F] [CharP F 2] (n : ℕ) :
    (Matrix.fromBlocks 0 1 (-1) 0 :
      Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F) * Matrix.fromBlocks 0 1 (-1) 0 = 1 := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [Matrix.fromBlocks, Matrix.mul_apply, Matrix.one_apply, Fintype.sum_sum_type,
      CharTwo.neg_eq]

theorem rckRPdp_J_transpose {F : Type} [Field F] [CharP F 2] (n : ℕ) :
    (Matrix.fromBlocks 0 1 (-1) 0 :
      Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F).transpose =
      Matrix.fromBlocks 0 1 (-1) 0 := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [Matrix.fromBlocks, Matrix.transpose, Matrix.one_apply, CharTwo.neg_eq, eq_comm]

theorem sfm4_frob_ne_one {p f : ℕ} (hp : p.Prime) (hf : 1 ≤ f) {K : Type} [Field K] [Finite K]
    (hK : Nat.card K = (p ^ f) ^ 3) {σ : K ≃+* K} (hσ : ∀ c, σ c = c ^ (p ^ f)) : σ ≠ 1 := by
  intro h1
  have hroot : ∀ c : K, c ^ (p ^ f) = c := fun c => by
    have := congrArg (fun τ : K ≃+* K => τ c) h1
    simpa [hσ] using this
  classical
  have := Fintype.ofFinite K
  have hQ : 1 < p ^ f := Nat.one_lt_pow (by omega) hp.one_lt
  have hdeg : (Polynomial.X ^ (p ^ f) - Polynomial.X : Polynomial K).natDegree = p ^ f :=
    Polynomial.natDegree_X_pow_sub_X hQ
  have hne : (Polynomial.X ^ (p ^ f) - Polynomial.X : Polynomial K) ≠ 0 := by
    intro h
    rw [h, Polynomial.natDegree_zero] at hdeg
    omega
  have hsub : (Finset.univ : Finset K).val ⊆
      (Polynomial.X ^ (p ^ f) - Polynomial.X : Polynomial K).roots := by
    intro c _
    rw [Polynomial.mem_roots hne, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, hroot c, sub_self]
  have hle := Polynomial.card_le_degree_of_subset_roots hsub
  rw [hdeg, Finset.card_univ, ← Nat.card_eq_fintype_card, hK] at hle
  generalize p ^ f = x at hle hQ
  have h2 : 2 ≤ x := hQ
  nlinarith [Nat.mul_le_mul_left x h2, Nat.mul_le_mul_left (x * x) h2]

open Matrix in
theorem spBlockGram_transpose {n : ℕ} {F : Type} [Field F] [CharP F 2] :
    (fromBlocks 0 1 (-1) 0 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F)ᵀ =
      fromBlocks 0 1 (-1) 0 := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [Matrix.fromBlocks, Matrix.one_apply, CharTwo.neg_eq, eq_comm]

lemma spBlockNegOne_eq_one {n : ℕ} {K : Type} [Field K] [CharP K 2] :
    (-1 : Matrix (Fin n) (Fin n) K) = 1 := by
  ext i j
  by_cases h : i = j <;> simp [Matrix.one_apply, h, CharTwo.neg_eq]

theorem timti_sub_one_mul_self {F : Type} [Field F] [CharP F 2]
    {ι : Type} [Fintype ι] [DecidableEq ι] {t : Matrix ι ι F} (ht : t * t = 1) :
    (t - 1) * (t - 1) = 0 := by
  have hadd : ∀ M : Matrix ι ι F, M + M = 0 := by
    intro M
    ext a b
    simp only [Matrix.add_apply, Matrix.zero_apply]
    exact CharTwo.add_self_eq_zero _
  have h : (t - 1) * (t - 1) = t * t + 1 - (t + t) := by
    rw [sub_mul, mul_sub, mul_one, one_mul]
    abel
  rw [h, ht, hadd t, sub_zero, hadd 1]

open scoped commutatorElement Matrix in
theorem vecMul_J {n : ℕ} {F : Type} [Field F] [CharP F 2]
    (v : Fin n ⊕ Fin n → F) :
    v ᵥ* (Matrix.fromBlocks 0 1 (-1) 0 :
        Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F) =
      Matrix.mulVec (Matrix.fromBlocks 0 1 (-1) 0 :
        Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F) v := by
  have hJ : (Matrix.fromBlocks 0 1 (-1) 0 :
      Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F)ᵀ =
      Matrix.fromBlocks 0 1 (-1) 0 := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [Matrix.fromBlocks, Matrix.one_apply, CharTwo.neg_eq, eq_comm]
  have h := Matrix.vecMul_transpose (Matrix.fromBlocks 0 1 (-1) 0 :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F) v
  rwa [hJ] at h

section

open Matrix
variable {F : Type*} [Field F] {r : ℕ}

theorem mul_self_sub_one_eq_zero [CharP F 2] {A : Matrix (Fin r) (Fin r) F}
    (hA : A * A = 1) : (A - 1) * (A - 1) = 0 := by
  have h2 : (1 : Matrix (Fin r) (Fin r) F) + 1 = 0 := by
    ext i j
    simp only [Matrix.add_apply, Matrix.zero_apply]
    exact CharTwo.add_self_eq_zero _
  have hAA : A + A = 0 := by
    ext i j
    simp only [Matrix.add_apply, Matrix.zero_apply]
    exact CharTwo.add_self_eq_zero _
  have h : (A - 1) * (A - 1) = A * A + 1 - (A + A) := by noncomm_ring
  rw [h, hA, h2, hAA, sub_zero]

end

section

open Matrix
variable {K : Type} [Field K] [CharP K 2] {m : ℕ}

theorem neg_one_matrix_eq : (-1 : Matrix (Fin m) (Fin m) K) = 1 := by
  ext i j
  simp [Matrix.one_apply, CharTwo.neg_eq]

end

section

open scoped MatrixGroups
open Matrix
variable {K : Type*} [Field K] {m : ℕ} [CharP K 2]

theorem add_self_eq_zero_matrix (M : Matrix (Fin m) (Fin m) K) : M + M = 0 := by
  ext i j
  simp [CharTwo.add_self_eq_zero]

end

section

open scoped MatrixGroups
open scoped CharTwo
open Matrix
variable {K : Type} [Field K] {n : ℕ} [CharP K 2]

theorem lagMat_add_self (M : Matrix (Fin n) (Fin n) K) : M + M = 0 := by
  rw [← two_smul K M, CharTwo.two_eq_zero, zero_smul]

end

section

open scoped commutatorElement Pointwise Matrix
variable {ι : Type} {F : Type} [Fintype ι] [DecidableEq ι] [Field F] [CharP F 2]

end

end

end CFSG

end

namespace CFSG.ClassicalGroups.Symplectic.InvolutionInverts
open Matrix
variable {K : Type} [Field K] [CharP K 2] {m : ℕ}

public theorem fromBlocks_mul_self :
    (Matrix.fromBlocks 0 1 (-1) 0 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) K) *
      Matrix.fromBlocks 0 1 (-1) 0 = 1 := by
  rw [Matrix.fromBlocks_multiply]
  simp [neg_one_matrix_eq]

end CFSG.ClassicalGroups.Symplectic.InvolutionInverts

namespace CFSG.ClassicalGroups.Symplectic.InvolutionInverts
open Matrix
variable {K : Type} [Field K] [CharP K 2] {m : ℕ}

public theorem fromBlocks_transpose_eq :
    (Matrix.fromBlocks 0 1 (-1) 0 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) K)ᵀ =
      Matrix.fromBlocks 0 1 (-1) 0 := by
  rw [Matrix.fromBlocks_transpose]
  simp [neg_one_matrix_eq]

end CFSG.ClassicalGroups.Symplectic.InvolutionInverts

namespace CFSG.StandardType.RCKRP

public theorem rckRPdp_J_isUnit_det {F : Type} [Field F] [CharP F 2] (n : ℕ) :
    IsUnit (Matrix.fromBlocks 0 1 (-1) 0 :
      Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F).det :=
  Matrix.isUnit_det_of_right_inverse (rckRPdp_J_mul_self n)

end CFSG.StandardType.RCKRP
