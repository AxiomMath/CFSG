module

public import Mathlib.GroupTheory.PGroup
import CFSG.Mathlib.SetTheory.Cardinal.Finite

public section

namespace CFSG.Quasithin.Fan86.Sym3

open Equiv

theorem sq_or_cube : ∀ g : Perm (Fin 3), g ≠ 1 → g ^ 2 = 1 ∨ g ^ 3 = 1 := by decide

theorem exists_noncomm : ∀ g : Perm (Fin 3), g ≠ 1 → g ^ 2 = 1 → ∃ h : Perm (Fin 3),
    h * g * h⁻¹ ≠ g := by decide

theorem mul_cube : ∀ g g' : Perm (Fin 3), g ≠ 1 → g ^ 2 = 1 → g' ≠ 1 → g' ^ 2 = 1 → g ≠ g' →
    (g * g') ^ 3 = 1 ∧ g * g' ≠ 1 := by decide

theorem eq_one_of_cube {g : Perm (Fin 3)} {m : ℕ} (h2 : g ^ (2 ^ m) = 1) (h3 : g ^ 3 = 1) :
    g = 1 := by
  have hcop : Nat.Coprime (2 ^ m) 3 := Nat.Coprime.pow_left m (by norm_num)
  have := pow_gcd_eq_one.2 ⟨h2, h3⟩
  rwa [hcop, pow_one] at this

theorem eq_top_of_dvd (R : Subgroup (Perm (Fin 3))) (h2 : 2 ∣ Nat.card R) (h3 : 3 ∣ Nat.card R) :
    R = ⊤ := by
  have h6 : 6 ∣ Nat.card R := by
    have : Nat.Coprime 2 3 := by norm_num
    simpa using this.mul_dvd_of_dvd_of_dvd h2 h3
  have hd : Nat.card R ∣ 6 := card_perm_three ▸ Subgroup.card_subgroup_dvd_card R
  have h : Nat.card R = 6 := Nat.dvd_antisymm hd h6
  exact Subgroup.eq_top_of_card_eq R (by rw [h, card_perm_three])

end CFSG.Quasithin.Fan86.Sym3
