module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import CFSG.GroupTheory.ABGLocalTools.SL2FieldAutPGammaL
import CFSG.LocalAnalysis.ComponentClassification.CatalogueSchreierLinearTwoAllFields

namespace CFSG.Quasithin.H.Om4
open Matrix
open CFSG.GorensteinWalter
open CFSG.ComponentClassification.CatalogueSchreierLinearTwo
open CFSG.ABGLocalTools
variable {K : Type} [Field K] [Finite K] [CharP K 2]

public theorem exists_eq_conj_map (α : MulAut (SpecialLinearGroup (Fin 2) K)) :
    ∃ (G : GL (Fin 2) K) (τ : K ≃+* K), ∀ b : SpecialLinearGroup (Fin 2) K,
      ((α b : SpecialLinearGroup (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) =
        (G : Matrix (Fin 2) (Fin 2) K) * (b : Matrix (Fin 2) (Fin 2) K).map τ *
          ((G⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) := by
  obtain ⟨x, hx⟩ := semilinearAction_surjective K (psl2MulAutOf α)
  obtain ⟨G, hG⟩ := QuotientGroup.mk_surjective x.left
  refine ⟨G, x.right, fun b => ?_⟩
  have h1 : ProjectiveSpecialLinearGroup.toPGL (psl2MulAutOf α (QuotientGroup.mk' _ b)) =
      ProjectiveSpecialLinearGroup.toPGL (semilinearAction K x (QuotientGroup.mk' _ b)) := by
    rw [hx]
  have hdecomp : x = SemidirectProduct.inl x.left * SemidirectProduct.inr x.right :=
    (SemidirectProduct.inl_left_mul_inr_right x).symm
  rw [psl2MulAutOf_mk, hdecomp, map_mul, semilinearAction_inl, semilinearAction_inr,
    MulAut.mul_apply, toPGL_pglAction, psl2FieldAut_toPGL] at h1
  change ProjGenLinGroup.mk (SpecialLinearGroup.toGL (α b)) =
    x.left * (pgl2FieldAut K) x.right (ProjGenLinGroup.mk (SpecialLinearGroup.toGL b)) *
      x.left⁻¹ at h1
  rw [pgl2FieldAut_apply, ← hG] at h1
  change ProjGenLinGroup.mk (SpecialLinearGroup.toGL (α b)) =
    ProjGenLinGroup.mk G * pgl2RingEquiv x.right
      (QuotientGroup.mk' _ (SpecialLinearGroup.toGL b)) * (ProjGenLinGroup.mk G)⁻¹ at h1
  rw [pgl2RingEquiv_mk] at h1
  change ProjGenLinGroup.mk (SpecialLinearGroup.toGL (α b)) =
    ProjGenLinGroup.mk G * ProjGenLinGroup.mk
      (GeneralLinearGroup.map x.right.toRingHom (SpecialLinearGroup.toGL b)) *
        (ProjGenLinGroup.mk G)⁻¹ at h1
  rw [← map_mul, ← map_inv, ← map_mul, ProjGenLinGroup.mk_eq_mk_iff] at h1
  obtain ⟨w, hw⟩ := h1
  have hw' := congrArg (fun A : GL (Fin 2) K => (A : Matrix (Fin 2) (Fin 2) K)) hw
  simp only [Units.val_mul, GeneralLinearGroup.coe_scalar] at hw'
  have hmap : ((GeneralLinearGroup.map x.right.toRingHom (SpecialLinearGroup.toGL b) :
      GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) = (b : Matrix (Fin 2) (Fin 2) K).map x.right :=
    rfl
  have hαb : ((SpecialLinearGroup.toGL (α b) : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) =
      ((α b : SpecialLinearGroup (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) := rfl
  rw [hmap, hαb] at hw'
  have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
  have hdetb : (b : Matrix (Fin 2) (Fin 2) K).det = 1 := b.2
  have hdetαb : ((α b : SpecialLinearGroup (Fin 2) K) : Matrix (Fin 2) (Fin 2) K).det = 1 :=
    (α b).2
  have hdG : (G : Matrix (Fin 2) (Fin 2) K).det * ((G⁻¹ : GL (Fin 2) K) :
      Matrix (Fin 2) (Fin 2) K).det = 1 := by
    rw [← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one]
  have hdτ : ((b : Matrix (Fin 2) (Fin 2) K).map x.right).det = 1 := by
    have : ((b : Matrix (Fin 2) (Fin 2) K).map x.right).det =
        x.right.toRingHom (b : Matrix (Fin 2) (Fin 2) K).det :=
      (RingHom.map_det x.right.toRingHom _).symm
    rw [this, hdetb, map_one]
  have hd := congrArg Matrix.det hw'
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, hdetαb, one_mul, Matrix.scalar_apply,
    Matrix.det_diagonal, Fin.prod_univ_two, hdτ, mul_one, hdG] at hd
  have hw1 : (w : K) = 1 := by
    have h3 : ((w : K) + 1) * ((w : K) + 1) = 0 := by linear_combination hd + ((w : K) + 1) * h2
    have h4 := mul_self_eq_zero.mp h3
    linear_combination h4 - h2
  rw [hw1, map_one, mul_one] at hw'
  exact hw'

end CFSG.Quasithin.H.Om4
