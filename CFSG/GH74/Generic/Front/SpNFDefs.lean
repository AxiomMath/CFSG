module

public import CFSG.GH74.Generic.Front.SpLA

public section

namespace CFSG.GH74.Generic

open Matrix

@[expose] def TensorNF {F : Type} [Field F] (A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) F) : Prop :=
  ∃ (P : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) F) (a G : Matrix (Fin 2) (Fin 2) F),
    IsUnit P.det ∧ A * P = P * fromBlocks a 0 0 a ∧
      Pᵀ * sp2Gram F * P = fromBlocks 0 G (-G) 0

end CFSG.GH74.Generic

end

namespace CFSG.GH74.Generic
open Matrix
variable {F : Type} [Field F]

public theorem tensorNF_of_basis (A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) F)
    (p q : Fin 2 → Fin 2 ⊕ Fin 2 → F) (a G : Matrix (Fin 2) (Fin 2) F)
    (hG : IsUnit G.det) (hGs : ∀ i j, G j i = G i j)
    (hp : ∀ j, A *ᵥ p j = ∑ i, a i j • p i) (hq : ∀ j, A *ᵥ q j = ∑ i, a i j • q i)
    (hpp : ∀ i j, sp2Form (p i) (p j) = 0) (hqq : ∀ i j, sp2Form (q i) (q j) = 0)
    (hpq : ∀ i j, sp2Form (p i) (q j) = G i j) : TensorNF A := by
  classical
  have hqp : ∀ i j, sp2Form (q i) (p j) = -G i j := fun i j => by
    rw [sp2Form_comm, hpq, hGs]
  have hgram : (sp2ColMat p q)ᵀ * sp2Gram F * sp2ColMat p q = fromBlocks 0 G (-G) 0 := by
    ext x y
    rw [sp2_gram_apply]
    rcases x with i | i <;> rcases y with j | j
    · rw [sp2ColMat_mulVec_inl, sp2ColMat_mulVec_inl, hpp]
      simp
    · rw [sp2ColMat_mulVec_inl, sp2ColMat_mulVec_inr, hpq]
      simp
    · rw [sp2ColMat_mulVec_inr, sp2ColMat_mulVec_inl, hqp]
      simp
    · rw [sp2ColMat_mulVec_inr, sp2ColMat_mulVec_inr, hqq]
      simp
  refine ⟨sp2ColMat p q, a, G, ?_, ?_, hgram⟩
  · have hG2 : G⁻¹ * G = 1 := Matrix.nonsing_inv_mul G hG
    have hT : (fromBlocks 0 (-G⁻¹) G⁻¹ 0 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) F) *
        fromBlocks 0 G (-G) 0 = 1 := by
      rw [fromBlocks_multiply]
      simp [hG2, ← fromBlocks_one]
    have hinv : ((fromBlocks 0 (-G⁻¹) G⁻¹ 0 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) F) *
        ((sp2ColMat p q)ᵀ * sp2Gram F)) * sp2ColMat p q = 1 := by
      rw [Matrix.mul_assoc, hgram, hT]
    exact isUnit_det_of_left_inverse hinv
  · ext x y
    rcases y with j | j
    · have h := congrFun (hp j) x
      simp only [mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
      simp [Matrix.mul_apply, Fintype.sum_sum_type, sp2ColMat, h, mul_comm]
    · have h := congrFun (hq j) x
      simp only [mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
      simp [Matrix.mul_apply, Fintype.sum_sum_type, sp2ColMat, h, mul_comm]

end CFSG.GH74.Generic
