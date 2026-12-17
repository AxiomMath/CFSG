module

public import CFSG.HardMathSupport.Solomon.Coordinator.LieSemisimple.ExcInnerLang.Core
public import CFSG.LocalAnalysis.RankTwoShapes.UnitaryFour.Bridge
public import CFSG.LocalAnalysis.StandardType.GGRecipeFieldExcLangCore
public import CFSG.Quasithin.Vol2.Ch10SecKGA318

public section

namespace CFSG.HardMathSupport.Solomon.Coordinator.LieComp.ExcCopy

open CFSG.Open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley
  CFSG.HardMathSupport.Timmesfeld.LangTorus CFSG.HardMathSupport.Timmesfeld.CrossChar
  CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley CFSG.LieType.AlgebraicGroups
  CFSG.LieType.Ree CFSG.StandardType.RecipeExcLang
open CFSG.HardMathSupport.Solomon.Coordinator CFSG.HardMathSupport.Solomon.Coordinator.LieSemisimple

set_option linter.unusedSectionVars false

theorem exists_form_E {τ : Tag} (hτ : τ = .E6 ∨ τ = .E7 ∨ τ = .E8) {K : Type} [Field K]
    [Finite K] {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (β : MulAut ↥(adjointGroup τ K))
    (hβ : β ^ p = 1) :
    ∃ (g : adjointGroup τ K) (a : Fin τ.rank → Kˣ) (σ : K ≃+* K),
      β = MulAut.conj g * exactNormalAut τ K a σ 0 ∧ σ ^ p = 1 := by
  classical
  obtain ⟨Θ, -, hΘ, -, -, -⟩ := ordinary_E_field_graph_quotient_and_involutions τ hτ K
  obtain ⟨-, -, hnf⟩ := ordinary_E_exact_automorphism_normal_form τ hτ K
  obtain ⟨g, a, σ, ε, hform⟩ := hnf β
  have hΘp : Θ β ^ p = 1 := by rw [← map_pow, hβ, map_one]
  rw [hΘ β g a σ ε hform] at hΘp
  have hσp : σ ^ p = 1 := by simpa using congrArg Prod.fst hΘp
  have hεp : exactE τ ∣ p * (ε : ℕ) := by
    have h2 : (Multiplicative.ofAdd ((ε : ℕ) : ZMod (exactE τ))) ^ p = 1 :=
      congrArg Prod.snd hΘp
    rw [← ofAdd_nsmul, ofAdd_eq_one] at h2
    rw [← ZMod.natCast_eq_zero_iff]
    simpa using h2
  have hcop : Nat.Coprime (exactE τ) p := by
    rcases hτ with h | h | h
    · rw [h]
      exact (Nat.coprime_primes Nat.prime_two hp).2 (Ne.symm hp2)
    · rw [h]
      exact Nat.coprime_one_left p
    · rw [h]
      exact Nat.coprime_one_left p
  have hε : (ε : ℕ) = 0 :=
    Nat.eq_zero_of_dvd_of_lt (hcop.dvd_of_dvd_mul_left hεp) ε.2
  rw [hε] at hform
  exact ⟨g, a, σ, eq_conj_mul_exactNormalAut_of_apply hform, hσp⟩

end CFSG.HardMathSupport.Solomon.Coordinator.LieComp.ExcCopy
