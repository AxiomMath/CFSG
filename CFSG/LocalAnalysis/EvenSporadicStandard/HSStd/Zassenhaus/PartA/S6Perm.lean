module

public import Mathlib.GroupTheory.Perm.Sign
import CFSG.LocalAnalysis.EvenSporadicStandard.HSStd.Zassenhaus.PartA.S6PermK

public section

namespace CFSG.EvenSporadicStandard.HSStd.Zassenhaus.PartA

theorem s6_exists_rho : ∀ i j : Fin 5, i ≠ j → ∃ ρ : Equiv.Perm (Fin 5), ρ ^ 3 = 1 ∧ ρ ≠ 1 ∧
    ρ * Equiv.swap i j = Equiv.swap i j * ρ := by
  decide +kernel

theorem s6_sign_of_pow_three {ρ : Equiv.Perm (Fin 5)} (h : ρ ^ 3 = 1) : Equiv.Perm.sign ρ = 1 := by
  have h1 := congrArg Equiv.Perm.sign h
  rw [map_pow, map_one] at h1
  rcases Int.units_eq_one_or (Equiv.Perm.sign ρ) with h2 | h2
  · exact h2
  · rw [h2] at h1
    exact absurd h1 (by decide)

end CFSG.EvenSporadicStandard.HSStd.Zassenhaus.PartA
