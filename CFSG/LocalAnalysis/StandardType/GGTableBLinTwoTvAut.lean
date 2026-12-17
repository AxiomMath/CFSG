module

public import CFSG.LocalAnalysis.ComponentInitial.LinearHigherAutomorphismGeneration
public import CFSG.LocalAnalysis.StandardType.GGTableBLinTwoTvRank
import CFSG.Mathlib.LinearAlgebra.Isomorphisms

public section

namespace CFSG.StandardType.LinTwoTv

open Matrix CFSG.LocalAnalysis.ComponentInitial CFSG.LocalAnalysis.ComponentInitial.LinearFlag

variable {K : Type} [Field K] [Finite K] {d : ℕ}

theorem exists_rank_pres_hom (hK : Nat.card K = 2) (hd : 3 ≤ d)
    (φ : MulAut (projectiveSL d K)) :
    ∃ Θ : GL (Fin d) K →* GL (Fin d) K, (∀ B, wtGL (Θ B) = wtGL B) ∧
      ∀ B, φ * conjAut d K B * φ⁻¹ = conjAut d K (Θ B) := by
  obtain ⟨M, σ, ε, hε, hφ⟩ := (automorphism_generation (K := K) hd).2 φ
  have hσ : σ = 1 := LocalAnalysis.GLTheoremA.CatB.U42Cat.E81C.ringEquiv_eq_one hK σ
  have htrans := standard_automorphism_transport (K := K) (n := d)
  have hδ : (dualAut d K)⁻¹ = dualAut d K := inv_eq_of_mul_eq_one_right htrans.2.2.2.1
  rw [hσ, map_one, mul_one] at hφ
  subst hφ
  interval_cases ε
  · refine ⟨(MulAut.conj M).toMonoidHom, fun B => wtGL_conj M B, fun B => ?_⟩
    rw [pow_zero, mul_one, ← map_inv, ← map_mul, ← map_mul]
    rfl
  · refine ⟨(MulAut.conj M).toMonoidHom.comp
      (Matrix.GeneralLinearGroup.inverseTranspose : GL (Fin d) K ≃* GL (Fin d) K).toMonoidHom,
      fun B => ?_, fun B => ?_⟩
    · exact (wtGL_conj M _).trans (wtGL_inverseTranspose B)
    · have h1 := htrans.2.2.2.2.1 B
      rw [pow_one, _root_.mul_inv_rev, hδ]
      calc conjAut d K M * dualAut d K * conjAut d K B * (dualAut d K * (conjAut d K M)⁻¹)
          = conjAut d K M * (dualAut d K * conjAut d K B * dualAut d K) *
              (conjAut d K M)⁻¹ := by group
        _ = conjAut d K (M * Matrix.GeneralLinearGroup.inverseTranspose B * M⁻¹) := by
          rw [h1, map_mul, map_mul, map_inv]
        _ = _ := rfl

end CFSG.StandardType.LinTwoTv

end
