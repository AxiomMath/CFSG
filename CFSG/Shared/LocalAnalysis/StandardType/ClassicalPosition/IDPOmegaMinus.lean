module

public import CFSG.LieType.Universal.Spin.Forms
import CFSG.LocalAnalysis.StandardType.ClassicalPosition.IDPOmegaMinus
import CFSG.LocalAnalysis.StandardType.ClassicalPosition.StepACore

namespace CFSG.StandardType.RCKRP
open CFSG.LieType.Universal
open CFSG.StandardType
open CFSG.StandardType.ClassicalPosition

public theorem spin_pow_eq_one_of_conj_POmegaMinus {F : Type} [Field F] [Finite F] [CharP F 2] {n : ℕ}
    {bq cq : F} (hirr : ∀ s : F, s ^ 2 + bq * s + cq ≠ 0) (hn : 4 ≤ n)
    {X : Type} [Group X] (ψ : spinGroup (Spin.quadMinus n F bq cq) →* X)
    (hψ : ψ.ker ≤ Subgroup.center (spinGroup (Spin.quadMinus n F bq cq)))
    {d : X} {p : ℕ} (hdp : d ^ p = 1) {s₀ : spinGroup (Spin.quadMinus n F bq cq)}
    (hconj : ∀ u, d⁻¹ * ψ u * d = ψ (s₀ * u * s₀⁻¹)) : s₀ ^ p = 1 := by
  have hinj : Function.Injective (Spin.spinMatrix (Spin.quadMinus n F bq cq)) :=
    (MonoidHom.ker_eq_bot_iff _).mp
      (Spin.ker_spinMatrix_quadMinus_eq_bot hirr (CharP.cast_eq_zero F 2))
  have hsl : IsGLLift (Spin.spinMatrix (Spin.quadMinus n F bq cq)) ψ
      (Spin.spinMatrix (Spin.quadMinus n F bq cq) s₀) d := by
    intro u
    exact ⟨s₀ * u * s₀⁻¹, by simp only [map_mul, map_inv], hconj u⟩
  have hslp : IsGLLift (Spin.spinMatrix (Spin.quadMinus n F bq cq)) ψ
      (Spin.spinMatrix (Spin.quadMinus n F bq cq) (s₀ ^ p)) 1 := by
    have h := hsl.pow p
    rw [hdp, ← map_pow] at h
    exact h
  apply conj_eq_unique_POmegaMinus n hirr hn ψ hψ (s' := 1)
  intro u
  obtain ⟨u', hu'j, hu'ψ⟩ := hslp u
  have h : u' = (s₀ ^ p) * u * (s₀ ^ p)⁻¹ :=
    hinj (by rw [hu'j]; simp only [map_mul, map_inv])
  rw [h] at hu'ψ
  simpa using hu'ψ.symm

end CFSG.StandardType.RCKRP
