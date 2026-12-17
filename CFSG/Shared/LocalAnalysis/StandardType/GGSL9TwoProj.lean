module

public import CFSG.LocalAnalysis.StandardType.GGHalfBlockTorus
public import CFSG.LocalAnalysis.StandardType.GGLinearFusionSLCent
import CFSG.LocalAnalysis.StandardType.GGSL9TwoProj

namespace CFSG.StandardType
open CFSG
open CFSG.StandardType.GGHalf (F2)
open Matrix

public theorem a8nr_exists_realizing {G : Type} [Group G] {K : Subgroup G}
    {φ : SpecialLinearGroup (Fin 9) F2 →* G} {hrange : φ.range = K}
    {A : GL (Fin 9) F2} {b : G}
    (hb : (b, A) ∈ LinFusion.ggInducedPairs φ) :
    ∃ k : ↥K, ∀ u : SpecialLinearGroup (Fin 9) F2,
      b * φ u * b⁻¹ = (k : G) * φ u * (k : G)⁻¹ := by
  obtain ⟨B, hB⟩ := (toGL_nine_bijective_of_card_two (K := F2) FF81.CentE6.card_F2).2 A
  have hBmat : (B : Matrix (Fin 9) (Fin 9) F2) = (A : Matrix (Fin 9) (Fin 9) F2) := by
    have := congrArg (fun X : GL (Fin 9) F2 => (X : Matrix (Fin 9) (Fin 9) F2)) hB
    simpa using this
  refine ⟨⟨φ B, ?_⟩, ?_⟩
  · rw [← hrange]; exact ⟨B, rfl⟩
  · intro u
    have h1 : b * φ u * b⁻¹ = φ (InnerDiagA.conjSL A u) :=
      (LinFusion.mem_ggInducedPairs.mp hb) u
    have h2 : InnerDiagA.conjSL A u = B * u * B⁻¹ :=
      LinFusion.conjSL_eq_of_smul (m := 8) (c := 1) (by simpa using hBmat) u
    calc b * φ u * b⁻¹ = φ (InnerDiagA.conjSL A u) := h1
      _ = φ (B * u * B⁻¹) := by rw [h2]
      _ = φ B * φ u * (φ B)⁻¹ := by rw [map_mul, map_mul, map_inv]

end CFSG.StandardType
