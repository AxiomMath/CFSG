module

public import Mathlib.GroupTheory.Perm.Centralizer
public import Mathlib.Data.Nat.Totient
import CFSG.Mathlib.GroupTheory.Perm.Cycle.Type
import CFSG.Shared.Mathlib.GroupTheory.Perm.Centralizer

public section

namespace CFSG.GH74.GLS

private theorem eq_one_of_commute_of_coprime {n d : ℕ} {σ π : Equiv.Perm (Fin n)} (hc : π * σ = σ * π)
    (hcop : Nat.Coprime (Nat.card ↥(Subgroup.centralizer ({σ} : Set (Equiv.Perm (Fin n))))) d)
    (hπ : π ^ d = 1) : π = 1 := by
  have hmem : π ∈ Subgroup.centralizer ({σ} : Set (Equiv.Perm (Fin n))) :=
    Subgroup.mem_centralizer_singleton_iff.2 hc
  let π' : ↥(Subgroup.centralizer ({σ} : Set (Equiv.Perm (Fin n)))) := ⟨π, hmem⟩
  have h1 : orderOf π' ∣ Nat.card ↥(Subgroup.centralizer ({σ} : Set (Equiv.Perm (Fin n)))) :=
    orderOf_dvd_natCard π'
  have h2 : orderOf π' ∣ d := orderOf_dvd_of_pow_eq_one (Subtype.ext (by simpa [π'] using hπ))
  have h3 : orderOf π' ∣ 1 := hcop ▸ Nat.dvd_gcd h1 h2
  have h4 : π' = 1 := orderOf_eq_one_iff.1 (Nat.dvd_one.1 h3)
  exact congrArg Subtype.val h4

theorem no_odd_commuting_five : ∀ σ π : Equiv.Perm (Fin 5), σ ^ 2 = 1 → σ ≠ 1 →
    Equiv.Perm.sign σ = 1 → π * σ = σ * π → π ^ 15 = 1 → π = 1 := by
  intro σ π hσ2 hσ1 hs hc hπ
  have hcard := Th2.AltInv.nat_card_centralizer_two_two (cycleType_eq_of_sq_eq_one (by norm_num) hσ2 hσ1 hs)
  exact eq_one_of_commute_of_coprime hc (by rw [hcard]; decide) hπ

theorem no_odd_commuting_six : ∀ σ π : Equiv.Perm (Fin 6), σ ^ 2 = 1 → σ ≠ 1 →
    Equiv.Perm.sign σ = 1 → π * σ = σ * π → π ^ 45 = 1 → π = 1 := by
  intro σ π hσ2 hσ1 hs hc hπ
  have hcard := Th2.AltInv.nat_card_centralizer_two_two (cycleType_eq_of_sq_eq_one (by norm_num) hσ2 hσ1 hs)
  exact eq_one_of_commute_of_coprime hc (by rw [hcard]; decide) hπ

end CFSG.GH74.GLS
