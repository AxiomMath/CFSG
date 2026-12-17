module

public import Init.Core
public import Init.Data.Int.Basic
public import Init.Data.Zero
public import Init.SimpLemmas
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Supplementary lemmas for `Mathlib.LinearAlgebra.Matrix.ToLin`

Lemmas about notions from `Mathlib.LinearAlgebra.Matrix.ToLin` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

lemma bmSDU_mulVec_eq_self_of_mem_range {F : Type} [Field F] {n : ℕ}
    {e : Matrix (Fin n) (Fin n) F} (hE : e * e = e)
    {x : Fin n → F} (hx : x ∈ LinearMap.range e.mulVecLin) : Matrix.mulVec e x = x := by
  obtain ⟨y, rfl⟩ := hx
  rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hE]

theorem eq_of_toMatrix_eq {K : Type} [Field K] {U : Type}
    [AddCommGroup U] [Module K U] {n : ℕ} (f : Module.Basis (Fin n) K U)
    {g h : U ≃ₗ[K] U}
    (H : LinearMap.toMatrix f f g.toLinearMap = LinearMap.toMatrix f f h.toLinearMap) : g = h := by
  have hL := (LinearMap.toMatrix f f).injective H
  ext x
  simpa using congrArg (fun L : U →ₗ[K] U => L x) hL

lemma ggJS2_toLin'_eq_toLinAlgEquiv' {K : Type} [Field K] {ι : Type} [Fintype ι]
    [DecidableEq ι] (M : Matrix ι ι K) :
    (Matrix.toLin' M : (ι → K) →ₗ[K] ι → K) = Matrix.toLinAlgEquiv' M := by
  ext v
  rfl

open scoped commutatorElement Matrix in
lemma mem_range_self' {K : Type} [Field K] {n : ℕ} (X : Matrix (Fin n) (Fin n) K)
    (v : Fin n → K) : X *ᵥ v ∈ LinearMap.range (Matrix.mulVecLin X) := ⟨v, by simp⟩

lemma nbrPSL_eq_one_of_range_top {n : ℕ} {F : Type} [Field F]
    {a : Matrix (Fin n) (Fin n) F} (ha : IsIdempotentElem a)
    (htop : LinearMap.range (Matrix.toLin' a) = ⊤) : a = 1 := by
  apply Matrix.toLin'.injective
  refine LinearMap.ext fun x => ?_
  obtain ⟨y, hy⟩ : x ∈ LinearMap.range (Matrix.toLin' a) := by
    rw [htop]
    trivial
  rw [Matrix.toLin'_apply' (1 : Matrix (Fin n) (Fin n) F), Matrix.mulVecLin_one, LinearMap.id_apply,
    ← hy, Matrix.toLin'_apply', Matrix.mulVecLin_apply a y, Matrix.mulVecLin_apply,
    Matrix.mulVec_mulVec, ha.eq]

theorem rckM3as_range_mulVecLin_ne_bot {n : ℕ} {F : Type} [Field F]
    {e : Matrix (Fin n) (Fin n) F} (he : e ≠ 0) :
    LinearMap.range (Matrix.mulVecLin e) ≠ ⊥ := by
  intro hbot
  apply he
  have h0 : Matrix.mulVecLin e = 0 := LinearMap.range_eq_bot.mp hbot
  refine Matrix.mulVec_injective ?_
  rw [← Matrix.coe_mulVecLin (M := e),
    ← Matrix.coe_mulVecLin (M := (0 : Matrix (Fin n) (Fin n) F)), h0, Matrix.mulVecLin_zero]

lemma rckRPgs_toLin'_apply_of_mem_range {ι K : Type} [Fintype ι] [DecidableEq ι]
    [Field K] {ε : Matrix ι ι K} (hidem : IsIdempotentElem ε) {w : ι → K}
    (hw : w ∈ LinearMap.range (Matrix.toLin' ε)) : (Matrix.toLin' ε) w = w := by
  obtain ⟨w', hw'⟩ := hw
  rw [← hw', Matrix.toLin'_apply', Matrix.mulVecLin_apply ε w', Matrix.mulVecLin_apply,
    Matrix.mulVec_mulVec, hidem.eq]

section

open Matrix
variable {F : Type} [Field F] {r : ℕ}

lemma ker_sub_ne_bot_of_mul_eq {M N : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) F}
    (hcomm : M * N = N * M) (hsq : M * M = N * N) (hM : M ≠ -N) :
    LinearMap.ker (Matrix.toLin' (M - N)) ≠ ⊥ := by
  intro hker
  obtain hzero := (Matrix.ker_mulVecLin_eq_bot_iff (M := M - N)).mp hker
  have hprod : (M - N) * (M + N) = 0 := by
    rw [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add, hcomm, hsq]
    abel
  have hsum : M + N = 0 := by
    rw [Matrix.ext_iff_mulVec]
    intro x
    have hy : (M - N) *ᵥ ((M + N) *ᵥ x) = 0 := by
      rw [Matrix.mulVec_mulVec, hprod, Matrix.zero_mulVec]
    have h0 := hzero ((M + N) *ᵥ x) hy
    simpa using h0
  exact hM (eq_neg_iff_add_eq_zero.mpr hsum)

lemma mem_ker_add_one_iff {A : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) F}
    {x : Fin r ⊕ Fin r → F} :
    x ∈ LinearMap.ker (Matrix.toLin' (A + 1)) ↔ A *ᵥ x = -x := by
  change Matrix.toLin' (A + 1) x = 0 ↔ A *ᵥ x = -x
  rw [Matrix.toLin'_apply', Matrix.mulVecLin_apply, Matrix.add_mulVec, Matrix.one_mulVec, add_eq_zero_iff_eq_neg]

lemma mem_ker_sub_iff {M N : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) F}
    {x : Fin r ⊕ Fin r → F} :
    x ∈ LinearMap.ker (Matrix.toLin' (M - N)) ↔ M *ᵥ x = N *ᵥ x := by
  change Matrix.toLin' (M - N) x = 0 ↔ M *ᵥ x = N *ᵥ x
  rw [Matrix.toLin'_apply', Matrix.mulVecLin_apply, Matrix.sub_mulVec, sub_eq_zero]

end

end CFSG

end

namespace CFSG.LocalAnalysis.WeakClosure81.PSpOuter
open Matrix
variable {F : Type} [Field F] {r : ℕ}

public lemma mem_ker_sub_one_iff {A : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) F}
    {x : Fin r ⊕ Fin r → F} :
    x ∈ LinearMap.ker (Matrix.toLin' (A - 1)) ↔ A *ᵥ x = x := by
  rw [mem_ker_sub_iff, Matrix.one_mulVec]

end CFSG.LocalAnalysis.WeakClosure81.PSpOuter
