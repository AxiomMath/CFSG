module

public import CFSG.LocalAnalysis.ProperTwoGeneratedCore.Lemma37.TwoANine.InductionSylow
import CFSG.Mathlib.Algebra.Group.Basic
import CFSG.Mathlib.Algebra.Group.Subgroup.Defs
import CFSG.Mathlib.Algebra.Group.Subgroup.MulOppositeLemmas
import CFSG.Mathlib.GroupTheory.OrderOfElement

public section

namespace CFSG.ProperTwoGeneratedCore.Lemma37.TwoANine.JankoEleven

open Subgroup

variable {G : Type} [Group G]

theorem mem_normalizer_oddCoreOf [Finite G] {C : Subgroup G} {g : G}
    (hg : g ∈ normalizer (C : Set G)) : g ∈ normalizer (oddCoreOf C : Set G) := by
  refine mem_normalizer_of_forall_conj_mem fun a ha => ?_
  set Y := (oddCoreOf C).map (MulAut.conj g).toMonoidHom
  have hYC : Y ≤ C := by
    rintro _ ⟨b, hb, rfl⟩
    exact conj_mem_of_mem_normalizer' hg (oddCoreOf_le C hb)
  have hCY : C ≤ normalizer (Y : Set G) := fun c hc => by
    refine mem_normalizer_of_forall_conj_mem fun y hy => ?_
    obtain ⟨b, hb, rfl⟩ := hy
    have hc' : g⁻¹ * c * g ∈ C := conj_inv_mem_of_mem_normalizer hg hc
    refine ⟨(g⁻¹ * c * g) * b * (g⁻¹ * c * g)⁻¹,
      conj_mem_of_mem_normalizer' (le_normalizer_oddCoreOf C hc') hb, ?_⟩
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    group
  have hodd : Odd (Nat.card Y) := by
    rw [Subgroup.card_map_of_injective (MulAut.conj g).injective]
    exact odd_card_oddCoreOf C
  exact le_oddCoreOf hYC hCY hodd ⟨a, ha, rfl⟩

theorem exists_fixed_mul_inverted {A : Subgroup G} (hA : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a)
    {u : G} (hu : u * u = 1) (huA : ∀ a ∈ A, u * a * u⁻¹ ∈ A) {a : G} (ha : a ∈ A)
    (ha3 : a ^ 3 = 1) :
    ∃ b ∈ A, ∃ c ∈ A, u * b * u⁻¹ = b ∧ u * c * u⁻¹ = c⁻¹ ∧ b * c = a := by
  have hu' : u⁻¹ = u := (eq_inv_of_mul_eq_one_left hu).symm
  have hxA : u * a * u⁻¹ ∈ A := huA a ha
  have hux : u * (u * a * u⁻¹) * u⁻¹ = a := by
    rw [hu', ← mul_assoc, ← mul_assoc, hu, one_mul, mul_assoc, hu, mul_one]
  have hcomm : a * (u * a * u⁻¹) = u * a * u⁻¹ * a := hA a ha _ hxA
  refine ⟨(a * (u * a * u⁻¹))⁻¹, inv_mem (mul_mem ha hxA), a⁻¹ * (u * a * u⁻¹),
    mul_mem (inv_mem ha) hxA, ?_, ?_, ?_⟩
  · calc u * (a * (u * a * u⁻¹))⁻¹ * u⁻¹ =
          ((u * a * u⁻¹) * (u * (u * a * u⁻¹) * u⁻¹))⁻¹ := by
          rw [conj_inv' u (a * (u * a * u⁻¹)), conj_mul_eq_mul_conj u a (u * a * u⁻¹)]
      _ = (a * (u * a * u⁻¹))⁻¹ := by rw [hux, ← hcomm]
  · calc u * (a⁻¹ * (u * a * u⁻¹)) * u⁻¹ =
          (u * a * u⁻¹)⁻¹ * (u * (u * a * u⁻¹) * u⁻¹) := by
          rw [conj_mul_eq_mul_conj u a⁻¹ (u * a * u⁻¹), conj_inv' u a]
      _ = (a⁻¹ * (u * a * u⁻¹))⁻¹ := by rw [hux, mul_inv_rev a⁻¹, inv_inv]
  · have h2 : a⁻¹ * a⁻¹ = a := by
      rw [← mul_inv_rev, inv_eq_iff_mul_eq_one, ← pow_two, ← pow_succ, ha3]
    have h3 : (u * a * u⁻¹)⁻¹ * a * (u * a * u⁻¹) = a := by
      rw [mul_assoc, hcomm, inv_mul_cancel_left]
    calc (a * (u * a * u⁻¹))⁻¹ * (a⁻¹ * (u * a * u⁻¹)) =
          (u * a * u⁻¹)⁻¹ * (a⁻¹ * a⁻¹) * (u * a * u⁻¹) := by group
      _ = a := by rw [h2, h3]

theorem conj_eq_inv_of_inf_eq_bot {A : Subgroup G} (hA : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a)
    {u : G} (hu : u * u = 1) (huA : ∀ a ∈ A, u * a * u⁻¹ ∈ A)
    (hfix : A ⊓ centralizer ({u} : Set G) = ⊥) {a : G} (ha : a ∈ A) : u * a * u⁻¹ = a⁻¹ := by
  have hu' : u⁻¹ = u := (eq_inv_of_mul_eq_one_left hu).symm
  have ha'A : u * a * u⁻¹ ∈ A := huA a ha
  have hua' : u * (u * a * u⁻¹) * u⁻¹ = a := by
    rw [hu', ← mul_assoc, ← mul_assoc, hu, one_mul, mul_assoc, hu, mul_one]
  have hmem : a * (u * a * u⁻¹) ∈ A ⊓ centralizer ({u} : Set G) := by
    refine ⟨mul_mem ha ha'A, mem_centralizer_singleton_iff_conj.mpr ?_⟩
    rw [conj_mul_eq_mul_conj, hua', hA _ ha'A a ha]
  rw [hfix, Subgroup.mem_bot] at hmem
  exact (eq_inv_of_mul_eq_one_right hmem)

theorem conj_eq_of_card_eq_three {W : Subgroup G} (hW : Nat.card W = 3) {s : G} (hs : s ^ 3 = 1)
    (hsW : ∀ w ∈ W, s * w * s⁻¹ ∈ W) {w : G} (hw : w ∈ W) : s * w * s⁻¹ = w := by
  have : Finite W := Nat.finite_of_card_ne_zero (by rw [hW]; norm_num)
  by_cases hw1 : w = 1
  · rw [hw1, mul_one, mul_inv_cancel]
  have hord : orderOf w = 3 := by
    have h := Subgroup.orderOf_dvd_natCard W hw
    rw [hW] at h
    rcases (Nat.dvd_prime Nat.prime_three).mp h with h | h
    · exact absurd (orderOf_eq_one_iff.mp h) hw1
    · exact h
  have hzW : zpowers w = W := Subgroup.eq_of_le_of_card_ge (zpowers_le.mpr hw)
    (by rw [hW, Nat.card_zpowers, hord])
  have hconj : ∀ x : G, s * x ^ 2 * s⁻¹ = (s * x * s⁻¹) ^ 2 := fun x => by
    rw [pow_two, pow_two]; group
  rcases mem_zpowers_three hord (hzW ▸ hsW w hw : s * w * s⁻¹ ∈ zpowers w) with h | h | h
  · rw [mul_inv_eq_one, mul_eq_left] at h
    exact absurd h hw1
  · exact h
  · exfalso
    have hinv : w⁻¹ = w ^ 2 := by
      have h3 : w ^ 3 = 1 := by rw [← hord]; exact pow_orderOf_eq_one w
      refine inv_eq_of_mul_eq_one_right ?_
      rw [← pow_succ']
      exact h3
    have h2 : s ^ 2 * w * (s ^ 2)⁻¹ = w := by
      calc s ^ 2 * w * (s ^ 2)⁻¹ = s * (s * w * s⁻¹) * s⁻¹ := by rw [pow_two]; group
        _ = w := by rw [h, hinv, hconj, h, inv_pow, ← hinv, inv_inv]
    have h3 : s ^ 3 * w * (s ^ 3)⁻¹ = w⁻¹ := by
      calc s ^ 3 * w * (s ^ 3)⁻¹ = s * (s ^ 2 * w * (s ^ 2)⁻¹) * s⁻¹ := by
            rw [pow_succ' s 2]; group
        _ = w⁻¹ := by rw [h2, h]
    rw [hs, one_mul, inv_one, mul_one] at h3
    have h4 : w ^ 2 = 1 := by rw [pow_two]; nth_rewrite 2 [h3]; exact mul_inv_cancel w
    have h5 := orderOf_dvd_of_pow_eq_one h4
    rw [hord] at h5
    norm_num at h5

end CFSG.ProperTwoGeneratedCore.Lemma37.TwoANine.JankoEleven
