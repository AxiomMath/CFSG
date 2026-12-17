module

public import CFSG.LocalAnalysis.ComponentInitial.EvenRankOneCover
public import CFSG.LocalAnalysis.ComponentInitial.LinearCoverHigher
public import CFSG.LocalAnalysis.ComponentInitial.UnitaryEvenCover
public import CFSG.LocalAnalysis.ComponentInitial.UnitaryOddCover
public import CFSG.LocalAnalysis.ComponentInitial.UnitaryEvenCoverLarge
public import CFSG.LocalAnalysis.ComponentInitial.UnitaryOddCoverLarge
public import CFSG.LocalAnalysis.ComponentInitial.UnitaryFiveCover
public import CFSG.LieType.Steinberg.CentralExt.PerfectCover

public section

namespace CFSG.LocalAnalysis.ComponentInitial

open Subgroup CFSG.Assembly.LowTwoRank

universe u

theorem even_higher_linear_unitary_perfect_central_kernel_odd_off_five_boundaries {E : Type*}
    {T : Type} [Group E] [Group T] [Finite E] [Finite T] [Group.IsPerfect E] (η : E →* T)
    (hη : Function.Surjective η) (hC : η.ker ≤ center E) {τ : StatedLieTag}
    (hτ : τ = .PSL ∨ τ = .PSU) {n f : ℕ} (hn : 3 ≤ n) (hf : 1 ≤ f)
    (hT : StatedClassicalModel T τ n 2 f)
    (hoff : (τ, n, f) ∉ [(.PSL, 3, 1), (.PSL, 3, 2), (.PSL, 4, 1), (.PSU, 4, 1), (.PSU, 6, 1)]) :
    Odd (Nat.card η.ker) := by
  have hL : CFSG.Blueprint.LieModel T τ n 2 f :=
    Or.inl ⟨by rcases hτ with rfl | rfl <;> decide, hT⟩
  refine odd_card_ker_of_two_cover_trivial η hη hC fun θ hθ hθC h2 => ?_
  rcases hτ with rfl | rfl
  ·
    rcases (show n = 3 ∨ 4 ≤ n by omega) with rfl | hn4
    · have hf3 : 3 ≤ f := by
        by_contra h
        interval_cases f <;> exact hoff (by simp)
      exact (LinearCover.even_linear_three_large_field_catalog_central_two_cover_trivial θ hθ hθC
        h2 hf3 hL).1
    · rcases (show f = 1 ∨ 2 ≤ f by omega) with rfl | hf2
      · have hn5 : 5 ≤ n := by
          by_contra h
          obtain rfl : n = 4 := by omega
          exact hoff (by simp)
        exact (LinearCover.even_higher_linear_prime_field_central_two_cover_trivial θ hθ hθC h2
          hn5 hL).1
      · exact (LinearCover.even_higher_linear_catalog_perfect_central_two_cover_trivial θ hθ hθC
          h2 hn4 hf2 hL).1
  ·
    rcases (show n = 3 ∨ 4 ≤ n by omega) with rfl | hn4
    ·
      have hf2 : 2 ≤ f := by
        obtain ⟨-, -, -, hne⟩ := hT.1
        by_contra h
        obtain rfl : f = 1 := by omega
        exact hne rfl
      exact (even_linear_unitary_rank_one_catalog_central_two_cover_trivial θ hθ h2 hθC
        (Or.inr ⟨f, hf2, hL⟩)).1
    · obtain ⟨r, rfl | rfl⟩ := Nat.even_or_odd' n
      ·
        rcases (show f = 1 ∨ 2 ≤ f by omega) with rfl | hf2
        · have hr : 4 ≤ r := by
            by_contra h
            interval_cases r <;> first | omega | exact hoff (by simp)
          exact (even_even_dimensional_unitary_prime_field_central_two_cover_trivial θ hθ hθC h2
            hr hL).1
        · exact (even_even_dimensional_unitary_catalog_perfect_central_two_cover_trivial θ hθ
            hθC h2 (by omega) hf2 hL).1
      ·
        rcases (show f = 1 ∨ 2 ≤ f by omega) with rfl | hf2
        · rcases (show r = 2 ∨ 3 ≤ r by omega) with rfl | hr
          · exact (even_unitary_five_prime_field_central_two_cover_trivial θ hθ hθC h2 hL).1
          · exact (even_odd_dimensional_unitary_prime_field_central_two_cover_trivial θ hθ hθC h2
              hr hL).1
        · exact (even_odd_dimensional_unitary_catalog_perfect_central_two_cover_trivial θ hθ hθC
            h2 (by omega) hf2 hL).1

end CFSG.LocalAnalysis.ComponentInitial
