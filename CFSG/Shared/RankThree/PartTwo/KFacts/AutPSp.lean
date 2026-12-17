module

public import CFSG.Assembly.GL83LieDefs
import CFSG.Mathlib.Order.Hom.PowersetCard
import CFSG.RankThree.PartTwo.KFacts.AutPSp

namespace CFSG.StandardType.SpTwoThree
open CFSG.Assembly
open CFSG.Assembly.LowTwoRank
open CFSG.Blueprint
open CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.SymplecticHigher
open CFSG.LocalAnalysis.ComponentInitial.SymplecticFlag

public theorem all_inner_statedProj {F : Type} [Field F] [Finite F] (hF : Nat.card F = 2) {r : ℕ}
    (hr : 3 ≤ r) (α : MulAut (StatedProj (StatedSp r F))) :
    ∃ g : StatedProj (StatedSp r F), α = MulAut.conj g := by
  have hF01 : ∀ c : F, c = 0 ∨ c = 1 := fun c => by
    by_cases h : c = 0
    · exact Or.inl h
    · exact Or.inr (eq_one_of_card_two hF h)
  obtain ⟨-, hform⟩ := automorphism_generation (K := F) (r := r) hr
  obtain ⟨A, σ, hα⟩ := hform α
  have hσ : fieldAut r F σ = 1 := by
    have : σ = 1 := by
      ext x
      rcases hF01 x with rfl | rfl <;> simp
    rw [this, map_one]
  have hA : (A : GL (Fin r ⊕ Fin r) F) ∈ StatedSp r F := by
    obtain ⟨μ, hμ⟩ := A.2
    have hμ1 : μ = 1 := Units.ext (by
      rcases hF01 (μ : F) with h | h
      · exact absurd h μ.ne_zero
      · exact h)
    subst hμ1
    rw [Units.val_one, one_smul] at hμ
    exact SymplecticTorusWeyl.mem_statedSp_iff.2 hμ
  refine ⟨proj r F ⟨A, hA⟩, ?_⟩
  rw [hα, hσ, mul_one, CFSG.RankThree.PartTwo.KFacts.conj_proj_eq_spConjAut]

end CFSG.StandardType.SpTwoThree
