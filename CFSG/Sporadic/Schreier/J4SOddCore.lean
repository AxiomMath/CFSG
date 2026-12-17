module

public import CFSG.LocalAnalysis.ComponentClassification.UnbalancedCatalogEvenCore
import CFSG.Mathlib.Algebra.Group.Subgroup.Lattice

public section

namespace CFSG.Sporadic.J4Schreier

open CFSG.ComponentClassification.UnbalancedCatalog

variable {M : Type*} [Group M]

abbrev oddCoreImage (X : Subgroup M) : Subgroup M := (CFSG.oddCore ↥X).map X.subtype

theorem oddCoreImage_le (X : Subgroup M) : oddCoreImage X ≤ X := by
  rintro _ ⟨q, -, rfl⟩
  exact q.2

theorem oddCoreImage_conj (X : Subgroup M) {x : M} (hx : x ∈ X) {r : M}
    (hr : r ∈ oddCoreImage X) : x * r * x⁻¹ ∈ oddCoreImage X := by
  obtain ⟨q, hq, rfl⟩ := hr
  refine ⟨⟨x, hx⟩ * q * ⟨x, hx⟩⁻¹, ?_, rfl⟩
  exact (inferInstance : (CFSG.oddCore ↥X).Normal).conj_mem q hq _

theorem odd_card_oddCoreImage [Finite M] (X : Subgroup M) : Odd (Nat.card (oddCoreImage X)) := by
  rw [Subgroup.card_map_of_injective X.subtype_injective]
  exact EvenCatalog.odd_card_oddCore

theorem oddCore_eq_bot_of_oddCoreImage (X : Subgroup M) (h : oddCoreImage X = ⊥) :
    CFSG.oddCore ↥X = ⊥ :=
  (Subgroup.map_eq_bot_iff_of_injective _ X.subtype_injective).mp h

theorem oddCore_eq_bot_of_normal [Finite M] {X N : Subgroup M} (hNX : N ≤ X)
    (hnorm : ∀ x ∈ X, ∀ n ∈ N, x * n * x⁻¹ ∈ N) (hN : CFSG.oddCore ↥N = ⊥)
    (hcent : ∀ x ∈ X, (∀ n ∈ N, x * n = n * x) → ∃ k : ℕ, x ^ 2 ^ k = 1) :
    CFSG.oddCore ↥X = ⊥ := by
  set R := oddCoreImage X with hRdef
  have hRN : R ⊓ N = ⊥ := by
    have hle := OmegaRadical.le_oddCore_of_normalized (Y := N) (S := R ⊓ N) inf_le_right
      (fun y hy s hs => ⟨oddCoreImage_conj X (hNX hy) hs.1, hnorm y (hNX hy) s hs.2⟩)
      (Odd.of_dvd_nat (odd_card_oddCoreImage X) (Subgroup.card_dvd_of_le inf_le_left))
    rw [hN, le_bot_iff] at hle
    rw [eq_bot_iff]
    intro x hx
    have hx' : (⟨x, hx.2⟩ : N) ∈ (R ⊓ N).subgroupOf N := Subgroup.mem_subgroupOf.mpr hx
    rw [hle, Subgroup.mem_bot] at hx'
    exact (Subgroup.mem_bot).mpr (congrArg Subtype.val hx')
  apply oddCore_eq_bot_of_oddCoreImage
  rw [eq_bot_iff]
  intro r hr
  rw [Subgroup.mem_bot]
  have hrX := oddCoreImage_le X hr
  obtain ⟨k, hk⟩ := hcent r hrX fun n hn =>
    commute_of_inf_eq_bot' (fun x hx y hy => oddCoreImage_conj X (hNX hx) hy)
      (fun x hx y hy => hnorm x (oddCoreImage_le X hx) y hy) hRN hr hn
  obtain ⟨q, hq, rfl⟩ := hr
  have := EvenCatalog.eq_one_of_mem_oddCore_of_two_pow hq (t := k) (Subtype.ext (by simpa using hk))
  rw [this]
  rfl

end CFSG.Sporadic.J4Schreier
