module

public import CFSG.RankThree.PartOne.KC.OrthogonalRegularCoverage
import CFSG.LocalAnalysis.ComponentInitial.TwoPrimeSolvable

namespace CFSG.HardMathSupport.Solomon.Coordinator.LieSemisimple
open scoped commutatorElement Pointwise
open Module
open CFSG.RankThree.PartOne.KCOrthogonal
open CFSG.LocalAnalysis.ComponentInitial

public theorem isSolvable_orthogonalGroup_of_smallFixedException {K : Type} [Field K] [Finite K]
    {W : Type*} [AddCommGroup W] [Module K W] [FiniteDimensional K W] (R : QuadraticForm K W)
    (hR : (QuadraticMap.polarBilin R).Nondegenerate) (h3 : 3 ≤ finrank K W)
    (hS : SmallFixedException R) : Group.IsSolvable ↥(TauCeti.QuadraticMap.orthogonalGroup R) := by
  classical
  have : Finite W := Module.finite_of_finite K
  have : Finite (W ≃ₗ[K] W) := Finite.of_injective (fun e : W ≃ₗ[K] W => (e : W → W))
    fun e₁ e₂ h => LinearEquiv.ext (congrFun h)
  have hno := (orthogonal_regular_space_coverage R hR h3).1 hS
  refine isSolvable_of_card_primeFactors_le_two ?_
  have hsub : (Nat.card ↥(TauCeti.QuadraticMap.orthogonalGroup R)).primeFactors ⊆ {2, 3} := by
    intro r hr
    have hrp : r.Prime := Nat.prime_of_mem_primeFactors hr
    have hdvd : r ∣ Nat.card ↥(TauCeti.QuadraticMap.orthogonalGroup R) :=
      Nat.dvd_of_mem_primeFactors hr
    have : Fact r.Prime := ⟨hrp⟩
    obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' r hdvd
    by_contra hne
    have h3r : 3 < r := by
      have h2 := hrp.two_le
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hne
      omega
    exact hno g r hrp h3r hg
  exact (Finset.card_le_card hsub).trans Finset.card_le_two

end CFSG.HardMathSupport.Solomon.Coordinator.LieSemisimple
