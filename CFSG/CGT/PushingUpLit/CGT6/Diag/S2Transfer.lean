module

public import Mathlib.GroupTheory.Transfer
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import CFSG.Mathlib.GroupTheory.OrderOfElement
import CFSG.Mathlib.FieldTheory.Finite.GaloisField

public section

namespace CFSG.CGT.PushingUpLit.CGT6.Diag.S2

open Subgroup

theorem ker_eq_bot_of_odd_central {E S : Type*} [Group E] [Finite E] [Group S] [Finite S]
    (hE : commutator E = ⊤) (ρ : E →* S) (hc : ρ.ker ≤ center E)
    (hodd : Odd (Nat.card ρ.ker))
    (hS : ∀ p : ℕ, p.Prime → Odd p → ¬ p ^ 2 ∣ Nat.card S) : ρ.ker = ⊥ := by
  by_contra hne
  have hne1 : Nat.card ρ.ker ≠ 1 := fun h => hne (Subgroup.eq_bot_of_card_eq _ h)
  have hp : (Nat.card ρ.ker).minFac.Prime := Nat.minFac_prime hne1
  generalize hpdef : (Nat.card ρ.ker).minFac = p at hp
  have : Fact p.Prime := ⟨hp⟩
  have hpdvd : p ∣ Nat.card ρ.ker := hpdef ▸ Nat.minFac_dvd _
  have hpodd : Odd p := Odd.of_dvd_nat hodd hpdvd
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' p hpdvd
  have hzo : orderOf (x : E) = p := by rw [Subgroup.orderOf_coe]; exact hx
  have hzc : (x : E) ∈ center E := hc x.2
  obtain ⟨P⟩ : Nonempty (Sylow p E) := inferInstance
  let f₀ : (P : Subgroup E) →* S := ρ.comp (P : Subgroup E).subtype
  have hker0 : f₀.rangeRestrict.ker ≤ center (P : Subgroup E) := by
    intro y hy
    rw [MonoidHom.ker_rangeRestrict, MonoidHom.mem_ker] at hy
    refine Subgroup.mem_center_iff.mpr fun g => Subtype.ext ?_
    exact Subgroup.mem_center_iff.mp (hc hy) (g : E)
  have hQp : IsPGroup p f₀.range :=
    (Sylow.isPGroup P).of_surjective f₀.rangeRestrict f₀.rangeRestrict_surjective
  obtain ⟨k, hk⟩ := (IsPGroup.iff_card).1 hQp
  have hk1 : k ≤ 1 := by
    by_contra hk2
    refine hS p hp hpodd ?_
    have h1 : p ^ 2 ∣ p ^ k := pow_dvd_pow p (by omega)
    exact h1.trans (hk ▸ Subgroup.card_subgroup_dvd_card _)
  have hcyc : IsCyclic f₀.range := by
    have : Nat.card f₀.range ∣ p := by
      rw [hk]
      simpa using pow_dvd_pow p hk1
    exact isCyclic_of_card_dvd_prime this
  have hcomm : IsMulCommutative (P : Subgroup E) :=
    MonoidHom.isMulCommutative_of_isCyclic_of_ker_le_center f₀.rangeRestrict hker0
  have hcop : Nat.Coprime (orderOf (x : E)) (P : Subgroup E).index := by
    rw [hzo]
    exact (Nat.Prime.coprime_iff_not_dvd hp).2 P.not_dvd_index
  have h1 := central_eq_one_of_abelian_index hE hzc hcop
  rw [h1, orderOf_one] at hzo
  exact hp.one_lt.ne hzo

theorem not_odd_prime_sq_dvd_sl2_four : ∀ p : ℕ, p.Prime → Odd p →
    ¬ p ^ 2 ∣ Nat.card (Matrix.SpecialLinearGroup (Fin 2) (GaloisField 2 2)) := by
  intro p hp hpo hdvd
  rw [card_sl2_gf4] at hdvd
  have hp2 : p ^ 2 ≤ 60 := Nat.le_of_dvd (by norm_num) hdvd
  have hp7 : p ≤ 7 := by nlinarith
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    have := Nat.odd_iff.mp hpo
    omega
  interval_cases p <;> revert hdvd <;> decide

end CFSG.CGT.PushingUpLit.CGT6.Diag.S2
