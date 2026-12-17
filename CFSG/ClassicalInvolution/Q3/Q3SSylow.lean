module

public import CFSG.ClassicalInvolution.Q3.Q3SBasic
import CFSG.Mathlib.GroupTheory.OrderOfElement
import CFSG.Shared.Assembly.Subnormal_2

public section

namespace CFSG.ClassicalInvolution.Q3

open CFSG.Open CFSG.ClassicalInvolution
open scoped MatrixGroups

section Subnormal

variable {Y : Type*} [Group Y] [Finite Y]

end Subnormal

section Witness

variable {F : Type} [Group F] [Finite F] {z : F} {L : Subgroup F}

theorem IsClassicalMember3.relIndex_centralizer_not_dvd (h : IsClassicalMember3 L z)
    (h9 : ¬ 9 ∣ Nat.card (Subgroup.centralizer ({z} : Set F))) :
    ¬ 3 ∣ L.relIndex (Subgroup.centralizer ({z} : Set F)) := by
  intro hd
  apply h9
  have hLC := h.le_centralizer
  have h1 := Subgroup.card_mul_index (L.subgroupOf (Subgroup.centralizer ({z} : Set F)))
  rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hLC).toEquiv] at h1
  rw [← h1]
  obtain ⟨a, ha⟩ := h.three_dvd_card
  obtain ⟨b, hb⟩ := hd
  change 9 ∣ Nat.card L * L.relIndex (Subgroup.centralizer ({z} : Set F))
  rw [ha, hb]
  exact ⟨a * b, by ring⟩

theorem IsClassicalMember3.mem_of_pow_three_eq_one (h : IsClassicalMember3 L z)
    (h9 : ¬ 9 ∣ Nat.card (Subgroup.centralizer ({z} : Set F))) {x : F}
    (hx : x ∈ Subgroup.centralizer ({z} : Set F)) (hx3 : x ^ 3 = 1) : x ∈ L :=
  isSubnormal_mem_of_pow_eq_one h.subnormal Nat.prime_three
    (h.relIndex_centralizer_not_dvd h9) hx (k := 1) (by simpa using hx3)

@[expose] def NoWeakClassical3At {F : Type} [Group F] (z : F) : Prop :=
  ∀ L : Subgroup F, ¬ IsClassicalMember3 L z

theorem NoWeakClassical3At.of_witness
    (h9 : ¬ 9 ∣ Nat.card (Subgroup.centralizer ({z} : Set F)))
    {g₁ g₂ : F} (h₁ : g₁ ∈ Subgroup.centralizer ({z} : Set F))
    (h₂ : g₂ ∈ Subgroup.centralizer ({z} : Set F)) (hg₁ : g₁ ^ 3 = 1) (hg₂ : g₂ ^ 3 = 1)
    (ht : (g₁ * g₂) ^ 2 = 1) (ht1 : g₁ * g₂ ≠ 1) (htz : g₁ * g₂ ≠ z) :
    NoWeakClassical3At z := by
  intro L hL
  have hg₁L := hL.mem_of_pow_three_eq_one h9 h₁ hg₁
  have hg₂L := hL.mem_of_pow_three_eq_one h9 h₂ hg₂
  have ho : orderOf (g₁ * g₂) = 2 := orderOf_eq_prime ht ht1
  exact htz (hL.eq_of_orderOf_eq_two (L.mul_mem hg₁L hg₂L) ho)

end Witness

end CFSG.ClassicalInvolution.Q3
