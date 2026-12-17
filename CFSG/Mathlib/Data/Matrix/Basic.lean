module

public import Mathlib.Algebra.Module.StablyFree.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.RingTheory.Coalgebra.IsFrobenius
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.HopfAlgebra.Basic
public import Mathlib.RingTheory.SimpleRing.Principal
public import Init.ByCases
public import Init.Classical
public import Init.Core
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.SimpLemmas
public import Mathlib.LinearAlgebra.Matrix.Basis
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.Tactic.NoncommRing

/-!
# Supplementary lemmas for `Mathlib.Data.Matrix.Basic`

Lemmas about notions from `Mathlib.Data.Matrix.Basic` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem scalar_eq_smul_one {K : Type} [Field K] (u : K) :
    (Matrix.scalar (Fin 3) u : Matrix (Fin 3) (Fin 3) K) = u • (1 : Matrix (Fin 3) (Fin 3) K) := by
  rw [Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]

section

open Matrix
variable {F : Type} [Field F]

set_option linter.unusedSectionVars false in
theorem mapMatrix_refl_four (X : Matrix (Fin 4) (Fin 4) F) : (RingEquiv.refl F).mapMatrix X = X := by
  ext i j
  simp

end

section

open Matrix
variable {K : Type*} [Field K]

theorem mul_scalar_two (B : Matrix (Fin 2) (Fin 2) K) (c : K) :
    B * Matrix.scalar (Fin 2) c = c • B := by
  ext i j
  simp [Matrix.scalar_apply, Matrix.mul_diagonal, mul_comm]

end

section

open Matrix
variable {K : Type*} [Field K] {σ : Type*} [Fintype σ] [DecidableEq σ]

theorem scalar_mulVec (a : K) (v : σ → K) : Matrix.scalar σ a *ᵥ v = a • v := by
  ext i
  simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]

end

section

open Matrix
variable {K : Type} [Field K] {d : ℕ}

end

section

open Matrix
variable {k : Type*} [Field k] {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
theorem map_map_ringEquiv (σ τ : k ≃+* k) (X : Matrix ι ι k) :
    (X.map τ).map σ = X.map ⇑(σ * τ) := by
  rw [Matrix.map_map]
  rfl

end

section

open Subgroup Matrix
variable {n : ℕ} {K : Type} [Field K]

theorem exists_vec_of_notMem {W : Submodule K (Fin n → K)} {v : Fin n → K}
    (hv : v ∉ W) : ∃ χ : Fin n → K, χ ⬝ᵥ v = 1 ∧ ∀ w ∈ W, χ ⬝ᵥ w = 0 := by
  obtain ⟨f, hf, hW⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hv inferInstance
  have key : ∀ w : Fin n → K, f w = (fun j => f (Pi.single j 1)) ⬝ᵥ w := by
    intro w
    conv_lhs => rw [← Finset.univ_sum_single w]
    rw [map_sum, dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show (Pi.single j (w j) : Fin n → K) = w j • Pi.single j 1 by
      ext k; by_cases hk : k = j <;> simp [hk], map_smul, smul_eq_mul, mul_comm]
  refine ⟨(f v)⁻¹ • fun j => f (Pi.single j 1), ?_, fun w hw => ?_⟩
  · rw [smul_dotProduct, ← key, smul_eq_mul, inv_mul_cancel₀ hf]
  · have h0 : f w = 0 := by
      have : f w ∈ W.map f := Submodule.mem_map_of_mem hw
      rwa [hW, Submodule.mem_bot] at this
    rw [smul_dotProduct, ← key, h0, smul_zero]

end

section

open scoped commutatorElement
open Matrix
variable {K : Type*} [Field K]

theorem scalar_fin_two_eq_smul_one (c : K) :
    Matrix.scalar (Fin 2) c = c • (1 : Matrix (Fin 2) (Fin 2) K) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

end

section

open scoped commutatorElement
open Matrix
variable {K : Type} [Field K]

theorem map_one_ringAut (M : Matrix (Fin 3) (Fin 3) K) : M.map (1 : K ≃+* K) = M := by
  ext i j
  rfl

theorem scalar_mul_eq_smul (c : K) (M : Matrix (Fin 6) (Fin 6) K) :
    Matrix.scalar (Fin 6) c * M = c • M := by
  ext i j
  simp [Matrix.scalar, Matrix.diagonal_mul, Matrix.smul_apply]

end

section

variable {K : Type*} [Field K] {m : ℕ}

theorem exists_dot_of_notMem {S : Submodule K (Fin m → K)} {d : Fin m → K} (hd : d ∉ S) :
    ∃ χ : Fin m → K, (∀ v ∈ S, χ ⬝ᵥ v = 0) ∧ χ ⬝ᵥ d = 1 := by
  obtain ⟨f, hfd, hS⟩ := Submodule.exists_le_ker_of_notMem hd
  let χ₀ : Fin m → K := fun i => f fun j => if i = j then 1 else 0
  have hf : ∀ v, f v = χ₀ ⬝ᵥ v := fun v => by
    rw [LinearMap.pi_apply_eq_sum_univ f v, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_eq_mul, mul_comm]
  refine ⟨(f d)⁻¹ • χ₀, fun v hv => ?_, ?_⟩
  · rw [smul_dotProduct, ← hf, LinearMap.mem_ker.1 (hS hv), smul_zero]
  · rw [smul_dotProduct, ← hf, smul_eq_mul, inv_mul_cancel₀ hfd]

end

section

theorem kgLangCSpAux_mapMatrix_iterate (m : ℕ) (𝕂 : Type) [Field 𝕂]
    (σ : 𝕂 ≃+* 𝕂) (n : ℕ) (a : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) 𝕂) :
    (⇑(RingHom.mapMatrix σ.toRingHom))^[n] a = a.map (σ ^ n) := by
  induction n with
  | zero => simp [Matrix.map_id]
  | succ n ih =>
      rw [Function.iterate_succ_apply', ih, RingHom.mapMatrix_apply, Matrix.map_map, pow_succ']
      rfl

theorem kgLangCSpAux_map_scalar (m : ℕ) (𝕂 : Type) [Field 𝕂]
    (σ : 𝕂 ≃+* 𝕂) (r : 𝕂) :
    (Matrix.scalar (Fin m ⊕ Fin m) r).map σ = Matrix.scalar (Fin m ⊕ Fin m) (σ r) := by
  ext i j
  simp only [Matrix.map_apply, Matrix.scalar_apply, Matrix.diagonal_apply, apply_ite σ, map_zero]

lemma matrix_scalar_eq_smul_one {K : Type*} [Semiring K] {m : Type*}
    [Fintype m] [DecidableEq m] (a : K) :
    Matrix.scalar m a = a • (1 : Matrix m m K) := by
  ext i j
  by_cases h : i = j <;> simp [Matrix.scalar_apply, h]

lemma rckLiftHom_rho_mul {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F]
    {ε : Matrix ι ι F} (hε : IsIdempotentElem ε) {x y : Matrix ι ι F}
    (_hx : x * ε = ε * x) (hy : y * ε = ε * y) :
    (x * ε + (1 - ε)) * (y * ε + (1 - ε)) = (x * y) * ε + (1 - ε) := by
  have hε' : ε * ε = ε := hε.eq
  have h1 : (1 - ε) * (1 - ε) = 1 - ε := by
    rw [sub_mul, one_mul, mul_sub, mul_one, hε']
    abel
  have hx0 : x * ε * (1 - ε) = 0 := by
    rw [mul_assoc, hε.mul_one_sub_self, mul_zero]
  have hy0 : (1 - ε) * (y * ε) = 0 := by
    rw [hy, ← mul_assoc, hε.one_sub_mul_self, zero_mul]
  calc
    (x * ε + (1 - ε)) * (y * ε + (1 - ε))
        = x * ε * (y * ε) + x * ε * (1 - ε) + (1 - ε) * (y * ε) +
            (1 - ε) * (1 - ε) := by noncomm_ring
    _ = x * ε * (y * ε) + (1 - ε) * (1 - ε) := by simp [hx0, hy0]
    _ = x * (ε * y) * ε + (1 - ε) * (1 - ε) := by noncomm_ring
    _ = x * (y * ε) * ε + (1 - ε) * (1 - ε) := by rw [hy]
    _ = x * y * ε + (1 - ε) := by
      rw [mul_assoc x (y * ε) ε, mul_assoc y ε ε, hε', ← mul_assoc x y ε, h1]

open Matrix in
theorem scalar_two_mulVec {K : Type*} [Field K] (c : K) (v : Fin 2 → K) :
    Matrix.scalar (Fin 2) c *ᵥ v = c • v := by
  funext i
  simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]

lemma tbl_one_sub_mul_eps {ι F : Type} [Fintype ι] [DecidableEq ι] [Ring F]
    {ε : Matrix ι ι F} (h : IsIdempotentElem ε) : (1 - ε) * ε = 0 := by
  rw [Matrix.sub_mul, Matrix.one_mul, h.eq, sub_self]

section

open Matrix
variable {F : Type} [Field F] {r : ℕ}

lemma mulVec_mem_span {M : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) F}
    {S : Set (Fin r ⊕ Fin r → F)}
    (hS : ∀ s ∈ S, M *ᵥ s ∈ Submodule.span F S) :
    ∀ w ∈ Submodule.span F S, M *ᵥ w ∈ Submodule.span F S := by
  set W : Submodule F (Fin r ⊕ Fin r → F) := Submodule.span F S with hW
  have hle : W ≤ W.comap (Matrix.toLin' M) := by
    rw [hW, Submodule.span_le]
    intro s hs
    change Matrix.toLin' M s ∈ W
    rw [Matrix.toLin'_apply', Matrix.mulVecLin_apply]
    exact hS s hs
  intro w hw
  have h := hle hw
  change Matrix.toLin' M w ∈ W at h
  rw [Matrix.toLin'_apply', Matrix.mulVecLin_apply] at h
  exact h

end

section

open Matrix
variable {K : Type*} [Field K] {n : ℕ}

theorem entries_eq_of_conj_eq_scalar (P Q : Matrix (Fin n) (Fin n) K) (hQP : Q * P = 1)
    (a : Fin n → K) (c : K) (h : P * diagonal a * Q = scalar (Fin n) c) (j : Fin n) :
    a j = c := by
  have h1 : diagonal a = scalar (Fin n) c := by
    calc diagonal a = (Q * P) * diagonal a * (Q * P) := by
          rw [hQP, Matrix.one_mul, Matrix.mul_one]
      _ = Q * (P * diagonal a * Q) * P := by simp only [Matrix.mul_assoc]
      _ = Q * scalar (Fin n) c * P := by rw [h]
      _ = scalar (Fin n) c := by
          rw [← (Matrix.scalar_commute c (fun _ => Commute.all _ _) Q).eq, Matrix.mul_assoc, hQP,
            Matrix.mul_one]
  have h2 := congrFun (congrFun h1 j) j
  simpa [Matrix.diagonal_apply_eq, Matrix.scalar_apply] using h2

theorem exists_eigenbasis_matrix (A : Matrix (Fin n) (Fin n) K)
    (hspan : ⊤ ≤ Submodule.span K {w : Fin n → K | ∃ μ : K, A *ᵥ w = μ • w}) :
    ∃ (P Q : Matrix (Fin n) (Fin n) K) (u : Fin n → K),
      P * Q = 1 ∧ Q * P = 1 ∧ A * P = P * diagonal u := by
  classical
  let b0 := Module.Basis.ofSpan hspan
  let e := b0.indexEquiv (Pi.basisFun K (Fin n))
  let b := b0.reindex e
  have hb : ∀ j, ∃ μ : K, A *ᵥ b j = μ • b j := by
    intro j
    have h : b0 (e.symm j) ∈ {w : Fin n → K | ∃ μ : K, A *ᵥ w = μ • w} :=
      Module.Basis.ofSpan_subset hspan ⟨e.symm j, rfl⟩
    simpa [b, Module.Basis.reindex_apply] using h
  choose u hu using hb
  refine ⟨(Pi.basisFun K (Fin n)).toMatrix b, b.toMatrix (Pi.basisFun K (Fin n)), u, ?_, ?_, ?_⟩
  · exact Module.Basis.toMatrix_mul_toMatrix_flip _ _
  · exact Module.Basis.toMatrix_mul_toMatrix_flip _ _
  · ext i j
    rw [Matrix.mul_diagonal]
    have h := congrFun (hu j) i
    simpa [Matrix.mul_apply, Module.Basis.toMatrix_apply, Matrix.mulVec, dotProduct,
      mul_comm] using h

end

section

open Matrix
variable {K : Type} [Field K]

theorem map_scalar_eq {n : ℕ} (ρ : K ≃+* K) (a : K) :
    (scalar (Fin n) a).map ρ = scalar (Fin n) (ρ a) := by
  rw [Matrix.scalar_apply, Matrix.scalar_apply, Matrix.diagonal_map (map_zero ρ)]

end

end

end CFSG

end

namespace CFSG.StandardType.TableC

public lemma tbl_one_sub_mul_one_sub {ι F : Type} [Fintype ι] [DecidableEq ι] [Ring F]
    {ε : Matrix ι ι F} (h : IsIdempotentElem ε) : (1 - ε) * (1 - ε) = 1 - ε := by
  rw [Matrix.mul_sub, Matrix.mul_one, tbl_one_sub_mul_eps h, sub_zero]

end CFSG.StandardType.TableC
