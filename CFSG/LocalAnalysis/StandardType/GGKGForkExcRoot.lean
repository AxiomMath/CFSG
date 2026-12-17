module

public import CFSG.LocalAnalysis.StandardType.GGKGForkExcRootRefl
public import CFSG.LocalAnalysis.StandardType.GGKGForkExcRootJ
public import CFSG.LocalAnalysis.StandardType.GGKGForkExcRootC
public import CFSG.LocalAnalysis.StandardType.GGKGForkTransfer

public section

namespace CFSG.StandardType

open CFSG CFSG.Assembly CFSG.Open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley
  CFSG.HardMathSupport.Timmesfeld.LangTorus

theorem ggKGExc_rootDatumAt
    {τ : Tag} {K : Type} [Field K] [Finite K] [CharP K 2] {p : ℕ}
    {E : Subgroup (adjointGroup τ K)} (hτ : τ = .E6 ∨ τ = .E7 ∨ τ = .E8 ∨ τ = .F4) (hp : p.Prime)
    (hp3 : 3 ≤ p) (hτ6 : τ = .E6 → 5 ≤ p) (hpq : p ∣ Nat.card K - 1) (F : ExcFrame τ K p E)
    (hw : F.w = 1) :
    GGKGRootDatumAt p E := by
  intro w₀ hrefl
  obtain ⟨γ, hγ, hγeq⟩ := ggKGExc_reflection_isRoot hτ hp hp3 hτ6 hpq F hw hrefl
  obtain ⟨w, hwJ, hwγ⟩ := ggKGExcJ_weyl hτ F hw hγ
  have h4 : 4 ≤ Nat.card K := by
    have hK1 : 1 < Nat.card K := Finite.one_lt_card
    have hle : p ≤ Nat.card K - 1 := Nat.le_of_dvd (by omega) hpq
    omega
  have hinf : E ⊓ Subgroup.centralizer ({w} : Set (adjointGroup τ K)) = ggKGExcHyp F γ :=
    ggRKC_inf_centralizer_eq_hyp F hwγ
  refine ⟨w, ?_, ggKGExcJ F γ, hwJ, ?_, ?_, ?_⟩
  · intro e he
    have hleft : ggKGExcY F (w * e * w⁻¹) =
        canonicalRep (coxeterSystem τ) (AlgebraicClosure K) (rootReflection γ) *
          ggKGExcY F e *
          (canonicalRep (coxeterSystem τ) (AlgebraicClosure K) (rootReflection γ))⁻¹ := by
      rw [map_mul, map_mul, map_inv, hwγ]
    have hright : ggKGExcY F (w₀ * e * w₀⁻¹) =
        canonicalRep (coxeterSystem τ) (AlgebraicClosure K) (rootReflection γ) *
          ggKGExcY F e *
          (canonicalRep (coxeterSystem τ) (AlgebraicClosure K) (rootReflection γ))⁻¹ := by
      rw [ggKGExcY_apply, ggKGExcY_apply]
      exact hγeq e he
    exact ggKGEj_Y_injective F (hleft.trans hright.symm)
  · rw [hinf]
    exact ⟨ggKGExcJ_le_centralizer hp hp3 F hγ,
      ggKGExcJ_subnormal hτ hp hp3 hτ6 hpq F hw hγ,
      ggKGEd_isQuasisimple_assembly (ggKGExcJ_quasisimple hτ F hw hγ h4)⟩
  · exact ggKGExcJ_dvd_card hτ F hw hγ hpq
  · intro a ha haw
    apply ggKGExcJ_layer hτ hp hp3 F hw hγ h4
    rw [← hinf]
    exact ⟨ha, Subgroup.mem_centralizer_singleton_iff.mpr haw.symm⟩

end CFSG.StandardType