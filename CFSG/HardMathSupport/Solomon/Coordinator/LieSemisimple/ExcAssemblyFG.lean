module

public import CFSG.HardMathSupport.Solomon.Coordinator.LieSemisimple.ExcAssemblyE

public section

namespace CFSG.HardMathSupport.Solomon.Coordinator.LieSemisimple

open CFSG.Open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley
  CFSG.HardMathSupport.Timmesfeld.LangTorus CFSG.HardMathSupport.Timmesfeld.CrossChar
  CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley CFSG.LieType.AlgebraicGroups
  CFSG.LieType.Ree

set_option linter.unusedSectionVars false


theorem perfectInLayer_exc_FG {τ : Tag} (hτ : τ = .F4 ∨ τ = .G2) {K : Type} [Field K]
    [Finite K] (hG2 : τ = .G2 → 3 ≤ Nat.card K) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hpK : ¬ p ∣ Nat.card K) (hmon : MonomialToralAt τ p)
    (β : MulAut ↥(adjointGroup τ K)) (hβ : β ^ p = 1) (hβ1 : β ≠ 1) : PerfectInLayer β := by
  classical
  obtain ⟨g, σ, hβe, hσp⟩ := CFSG.HardMathSupport.Solomon.Coordinator.LieSemisimple.exists_form_FG hτ hG2 hp hp2 β hβ
  by_cases hσ : σ = 1
  · subst hσ
    rw [exactNormalAut_one_one_zero, mul_one] at hβe
    subst hβe
    have hτ5 : τ = .G2 ∨ τ = .F4 ∨ τ = .E6 ∨ τ = .E7 ∨ τ = .E8 := by
      rcases hτ with h | h <;> simp [h]
    have hperf : commutator ↥(adjointGroup τ K) = ⊤ := by
      rcases hτ with h | h
      · exact single_edge_perfect τ K (by simp [h])
      · subst h
        exact (CFSG.LieType.Steinberg.Adjoint.isPerfect_g2_of_three_le_card K
          (hG2 rfl)).commutator_eq_top
    have hgp : g ^ p = 1 := by
      have : MulAut.conj (g ^ p) = MulAut.conj 1 := by rw [map_pow, hβ, map_one]
      exact mulAut_conj_injective_of_center_eq_bot center_adjointGroup_eq_bot this
    have hg1 : (g : ModGL τ K) ≠ 1 := fun h1 => hβ1 (by
      have : g = 1 := Subtype.ext h1
      rw [this, map_one])
    have hsmall : τ = .G2 → 5 ≤ p ∨ 4 ≤ Nat.card K := fun hτG2 => by
      have h3 := hG2 hτG2
      have hp3 : 3 ≤ p := by have := hp.two_le; omega
      by_cases hp3' : p = 3
      · subst hp3'
        right
        have hK3 : Nat.card K ≠ 3 := fun h' => hpK (by rw [h'])
        omega
      · left
        have h4 : p ≠ 4 := fun h' => by rw [h'] at hp; exact absurd hp (by norm_num)
        omega
    exact perfectInLayer_exc_inner_untw hτ5 hp hpK hsmall hmon hperf (MulAut.conj g) g
      (baseChangeGL_mem_adjointGroup _ g.2) (fun c => by simp [MulAut.conj_apply])
      (by rw [← Subgroup.coe_pow, hgp]; rfl) hg1
  · rw [hβe]
    exact perfectInLayer_exc_field τ hp g 1 σ hσ hσp (by rw [← hβe]; exact hβ)

end CFSG.HardMathSupport.Solomon.Coordinator.LieSemisimple
