module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Data.Matrix.Block
public import Init.Core
public import Init.Data.Fin.Basic
public import Init.Data.Nat.Basic
public import Init.Data.Sum.Basic
public import Init.Data.Zero
public import Init.SimpLemmas
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Supplementary lemmas for `Mathlib.Data.Matrix.Block`

Lemmas about notions from `Mathlib.Data.Matrix.Block` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

section

open Matrix
variable {F : Type} [Field F] [CharP F 2]

omit [CharP F 2] in
theorem ul_mul {M N : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) F}
    (hN : N.toBlocks₂₁ = 0) : (M * N).toBlocks₁₁ = M.toBlocks₁₁ * N.toBlocks₁₁ := by
  conv_lhs => rw [← fromBlocks_toBlocks M, ← fromBlocks_toBlocks N]
  rw [fromBlocks_multiply, toBlocks_fromBlocks₁₁, hN, Matrix.mul_zero, add_zero]

end

section

open Matrix
variable {K : Type} [Field K]

theorem symJ_mul_self (m : ℕ) :
    (fromBlocks 0 1 (-1) 0 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) K) *
      fromBlocks 0 1 (-1) 0 = -1 := by
  rw [fromBlocks_multiply, ← fromBlocks_one, fromBlocks_neg]
  simp

end

section

open scoped commutatorElement
open Matrix
variable {F : Type} [Field F]

theorem fromBlocks_diag_mul (a b c d : Matrix (Fin 2) (Fin 2) F) :
    fromBlocks a 0 0 b * fromBlocks c 0 0 d = fromBlocks (a * c) 0 0 (b * d) := by
  rw [fromBlocks_multiply]
  simp

end

section

variable {F : Type} {F' : Type} [Field F] [Field F']

theorem gram_map (r : F →+* F') :
    (Matrix.fromBlocks 0 1 (-1) 0 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) F).map r =
      Matrix.fromBlocks 0 1 (-1) 0 := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [Matrix.fromBlocks, Matrix.one_apply]

end

section

theorem bmDPS_transpose_fromBlocks {m n m' n' : Type*} {F : Type}
    (A : Matrix m m' F) (B : Matrix m n' F) (C : Matrix n m' F) (D : Matrix n n' F) :
    Matrix.transpose (Matrix.fromBlocks A B C D) =
      Matrix.fromBlocks (Matrix.transpose A) (Matrix.transpose C)
        (Matrix.transpose B) (Matrix.transpose D) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [Matrix.fromBlocks, Matrix.transpose_apply]

theorem bmdual_block_diag_inner (R r' : ℕ) {F : Type} [Field F]
    {D : Matrix (Fin (R + 1) ⊕ Fin r') (Fin (R + 1) ⊕ Fin r') F}
    (h : D * Matrix.fromBlocks (0 : Matrix (Fin (R + 1)) (Fin (R + 1)) F)
          (0 : Matrix (Fin (R + 1)) (Fin r') F) (0 : Matrix (Fin r') (Fin (R + 1)) F)
          (1 : Matrix (Fin r') (Fin r') F) =
        Matrix.fromBlocks (0 : Matrix (Fin (R + 1)) (Fin (R + 1)) F)
          (0 : Matrix (Fin (R + 1)) (Fin r') F) (0 : Matrix (Fin r') (Fin (R + 1)) F)
          (1 : Matrix (Fin r') (Fin r') F)) :
    ∃ E : Matrix (Fin (R + 1)) (Fin (R + 1)) F, ∃ G : Matrix (Fin r') (Fin (R + 1)) F,
      D = Matrix.fromBlocks E 0 G 1 := by
  let E : Matrix (Fin (R + 1)) (Fin (R + 1)) F := Matrix.toBlocks₁₁ D
  let G : Matrix (Fin r') (Fin (R + 1)) F := Matrix.toBlocks₂₁ D
  refine ⟨E, G, ?_⟩
  have h' := h
  rw [← Matrix.fromBlocks_toBlocks D] at h'
  rw [Matrix.fromBlocks_multiply] at h'
  simp only [Matrix.mul_zero, add_zero, zero_add, Matrix.mul_one] at h'
  rw [Matrix.fromBlocks_inj] at h'
  obtain ⟨-, h12, -, h22⟩ := h'
  have h12' : Matrix.toBlocks₁₂ D = 0 := h12
  have h22' : Matrix.toBlocks₂₂ D = 1 := h22
  nth_rewrite 1 [← Matrix.fromBlocks_toBlocks D]
  rw [h12', h22']

open scoped Matrix in
theorem burnsideKD_fromBlocks_one_mulVec {K : Type} [Field K] (C : Matrix (Fin 2) (Fin 2) K)
    (v : Fin 2 ⊕ Fin 2 → K) (i : Fin 2) :
    (Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) K) C (0 : Matrix (Fin 2) (Fin 2) K)
        (1 : Matrix (Fin 2) (Fin 2) K) *ᵥ v) (Sum.inl i) =
      v (Sum.inl i) + ∑ j, C i j * v (Sum.inr j) ∧
    (Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) K) C (0 : Matrix (Fin 2) (Fin 2) K)
        (1 : Matrix (Fin 2) (Fin 2) K) *ᵥ v) (Sum.inr i) = v (Sum.inr i) := by
  constructor <;>
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]

open scoped Matrix in
theorem k328r7p_sp_iff_unitary_blocks (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (P Q : Matrix (Fin 3) (Fin 3) F) :
    (Matrix.fromBlocks P Q Q (P + Q))ᵀ *
        Matrix.fromBlocks (0 : Matrix (Fin 3) (Fin 3) F) 1 1 0 *
        Matrix.fromBlocks P Q Q (P + Q) =
      Matrix.fromBlocks (0 : Matrix (Fin 3) (Fin 3) F) 1 1 0 ↔
    (Matrix.fromBlocks (P + Q) Q Q P)ᵀ * Matrix.fromBlocks P Q Q (P + Q) = 1 := by
  have hT1 : (Matrix.fromBlocks P Q Q (P + Q))ᵀ =
      Matrix.fromBlocks Pᵀ Qᵀ Qᵀ (P + Q)ᵀ := Matrix.fromBlocks_transpose _ _ _ _
  have hT2 : (Matrix.fromBlocks (P + Q) Q Q P)ᵀ =
      Matrix.fromBlocks (P + Q)ᵀ Qᵀ Qᵀ Pᵀ := Matrix.fromBlocks_transpose _ _ _ _
  have hT3 : (P + Q)ᵀ = Pᵀ + Qᵀ := Matrix.transpose_add P Q
  rw [hT1, hT2, hT3]
  rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.mul_one, zero_add, add_zero]
  rw [← Matrix.fromBlocks_one]
  rw [Matrix.fromBlocks_inj, Matrix.fromBlocks_inj]
  constructor <;> rintro ⟨h11, h12, h21, h22⟩ <;>
    exact ⟨h21, h22, h11, h12⟩

theorem rckRPdp_J_mulVec_inl {F : Type} [Field F] (n : ℕ)
    (x : Fin n ⊕ Fin n → F) (i : Fin n) :
    (Matrix.fromBlocks 0 1 (-1) 0 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F).mulVec x
      (Sum.inl i) = x (Sum.inr i) := by
  simp [Matrix.fromBlocks, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]

theorem rckRPdp_J_mulVec_inr {F : Type} [Field F] (n : ℕ)
    (x : Fin n ⊕ Fin n → F) (i : Fin n) :
    (Matrix.fromBlocks 0 1 (-1) 0 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F).mulVec x
      (Sum.inr i) = -x (Sum.inl i) := by
  simp [Matrix.fromBlocks, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]

section

open Matrix
variable {K : Type} [Field K] [CharP K 2] {m : ℕ}

omit [CharP K 2] in
theorem fromBlocks_alternating (v : Fin m ⊕ Fin m → K) :
    v ⬝ᵥ (Matrix.fromBlocks 0 1 (-1) 0 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) K) *ᵥ v = 0 := by
  simp [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.one_apply, mul_comm]

end

end

end CFSG

end

namespace CFSG.StandardType.RCKRP

public theorem rckRPdp_J_alt {F : Type} [Field F] (n : ℕ) (x : Fin n ⊕ Fin n → F) :
    x ⬝ᵥ (Matrix.fromBlocks 0 1 (-1) 0 :
      Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F).mulVec x = 0 := by
  have h1 := rckRPdp_J_mulVec_inl n x
  have h2 := rckRPdp_J_mulVec_inr n x
  rw [dotProduct, Fintype.sum_sum_type]
  simp only [h1, h2, mul_neg, Finset.sum_neg_distrib]
  rw [Finset.sum_congr rfl (fun i _ => mul_comm (x (Sum.inl i)) (x (Sum.inr i)))]
  simp

end CFSG.StandardType.RCKRP

namespace CFSG.RankThree.PartTwo.Sec21.Item211Res4Proof
open CFSG
open Matrix
variable {K : Type} [Field K]

public theorem fromBlocks_diag_pow (a b : Matrix (Fin 2) (Fin 2) K) (j : ℕ) :
    (fromBlocks a 0 0 b) ^ j = fromBlocks (a ^ j) 0 0 (b ^ j) := by
  induction j with
  | zero => simp [fromBlocks_one]
  | succ j ih => rw [pow_succ, ih, fromBlocks_diag_mul, pow_succ, pow_succ]

end CFSG.RankThree.PartTwo.Sec21.Item211Res4Proof
