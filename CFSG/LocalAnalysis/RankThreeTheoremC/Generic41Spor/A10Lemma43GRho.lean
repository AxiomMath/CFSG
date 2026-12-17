module

public import CFSG.LocalAnalysis.RankThreeTheoremC.Generic49U3.Case2K0
public import CFSG.Adapters.ProjectiveSpecialLinear
public import CFSG.LocalAnalysis.AGLEmbeddingD2.Ambient
public import CFSG.LocalAnalysis.RankThreeTheoremC.Generic41Spor.Defs
import CFSG.Mathlib.Algebra.Group.End
import CFSG.Mathlib.Algebra.Group.Subgroup.Basic

public section

namespace CFSG.LocalAnalysis.RankThreeTheoremC.Generic41Spor

open CFSG.Open CFSG.RankThreeCoreUniqueness.Helpers CFSG.ABGLocalTools Subgroup
open CFSG.LocalAnalysis.RankThreeTheoremC.Generic49U3 (u3S u3T u3K0)

variable {G : Type} [Group G] [Finite G] {P : Sylow 5 G} {M : Subgroup G} {x : G} {J : Subgroup G}

theorem a10_rho (hc : PointConfig IsA10Type G 5 P M x J) {Q : Type} [Group Q] [Finite Q]
    (ψ : ↥J →* Q) (hψ : Function.Surjective ψ) (hker : ψ.ker = (rankThreePrimeCore 5 J).subgroupOf J)
    {W : Subgroup G} (hW : W ≤ Subgroup.centralizer ({x} : Set G)) :
    ∃ ρ : ↥W →* MulAut Q,
      (∀ (w : ↥W) (j : ↥J) (hj : (w : G) * (j : G) * (w : G)⁻¹ ∈ J),
        ρ w (ψ j) = ψ ⟨(w : G) * (j : G) * (w : G)⁻¹, hj⟩) ∧
      ∀ w : ↥W, ρ w = 1 → (w : G) ∈ u3K0 5 x J := by
  have hPN : W ≤ Subgroup.normalizer (J : Set G) := hW.trans hc.cent_le
  obtain ⟨ι, hι⟩ := sps_conj_hom J W hPN
  have hOker : ∀ j : J, ψ j = 1 ↔ (j : G) ∈ rankThreePrimeCore 5 J := by
    intro j
    rw [← MonoidHom.mem_ker, hker, Subgroup.mem_subgroupOf]
  have hιker : ∀ (c : W) (j : J), ψ j = 1 → ψ (ι c j) = 1 := by
    intro c j hj
    rw [hOker] at hj ⊢
    rw [hι]
    exact Generic49U3.core_conj_aux (hPN c.2) hj
  obtain ⟨θ, hθ⟩ := sps_descent ψ hψ ι hιker
  refine ⟨θ, fun w j hj => ?_, fun w hw1 => ?_⟩
  · rw [hθ]
    congr 1
    exact Subtype.ext (hι w j)
  · refine ⟨hW w.2, hPN w.2, fun j hj => ?_⟩
    have h1 : ψ (ι w ⟨j, hj⟩) = ψ ⟨j, hj⟩ := by
      rw [← hθ, hw1]; rfl
    have h2 : ψ ((ι w ⟨j, hj⟩) * ⟨j, hj⟩⁻¹) = 1 := by
      rw [map_mul, map_inv, h1, mul_inv_cancel]
    have h3 := (hOker _).mp h2
    simpa [hι] using h3

end CFSG.LocalAnalysis.RankThreeTheoremC.Generic41Spor
