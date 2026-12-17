module

public import CFSG.LocalAnalysis.EvenSporadicStandard.HNRecog.Section3.SuborbitFacts
import CFSG.Mathlib.SetTheory.Cardinal.Finite

public section

namespace CFSG.EvenSporadicStandard.HNRecog.Section3Model

open Subgroup CFSG.EvenSporadicStandard.HNRecog CFSG.EvenSporadicStandard.HNRecog.Section3

variable {G : Type} [Group G]

theorem quotShape_sym3 [Finite G] {M N : Subgroup G} (hNM : N ≤ M)
    (hnorm : ∀ m ∈ M, ∀ n ∈ N, m * n * m⁻¹ ∈ N) (hcard : Nat.card M = 6 * Nat.card N)
    {m₁ m₂ : G} (h₁ : m₁ ∈ M) (h₂ : m₂ ∈ M) (hc : m₁ * m₂ * m₁⁻¹ * m₂⁻¹ ∉ N) :
    QuotShape M N (Sym 3) := by
  have hN : (N.subgroupOf M).Normal :=
    (Subgroup.normal_subgroupOf_iff hNM).mpr fun h m hh hm => hnorm m hm h hh
  refine ⟨hN, ?_⟩
  have hcardN : Nat.card ↥(N.subgroupOf M) = Nat.card N :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hNM).toEquiv
  have hpos : 0 < Nat.card N := Nat.card_pos
  have hq : Nat.card (↥M ⧸ N.subgroupOf M) = 6 := by
    have h := Subgroup.card_eq_card_quotient_mul_card_subgroup (N.subgroupOf M)
    rw [hcardN, hcard] at h
    exact (Nat.eq_of_mul_eq_mul_right hpos h).symm
  let q₁ : ↥M ⧸ N.subgroupOf M := QuotientGroup.mk ⟨m₁, h₁⟩
  let q₂ : ↥M ⧸ N.subgroupOf M := QuotientGroup.mk ⟨m₂, h₂⟩
  refine perm3_of_card_six hq ⟨q₁, q₂, fun h => hc ?_⟩
  have hmem : m₁ * m₂ * m₁⁻¹ * m₂⁻¹ ∈ M :=
    M.mul_mem (M.mul_mem (M.mul_mem h₁ h₂) (M.inv_mem h₁)) (M.inv_mem h₂)
  have h1 : (QuotientGroup.mk (⟨m₁ * m₂ * m₁⁻¹ * m₂⁻¹, hmem⟩ : ↥M) :
      ↥M ⧸ N.subgroupOf M) = 1 := by
    have e : (⟨m₁ * m₂ * m₁⁻¹ * m₂⁻¹, hmem⟩ : ↥M) =
        ⟨m₁, h₁⟩ * ⟨m₂, h₂⟩ * ⟨m₁, h₁⟩⁻¹ * ⟨m₂, h₂⟩⁻¹ := rfl
    rw [e, QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_mul,
      QuotientGroup.mk_inv, QuotientGroup.mk_inv]
    change q₁ * q₂ * q₁⁻¹ * q₂⁻¹ = 1
    rw [h]
    group
  exact Subgroup.mem_subgroupOf.mp ((QuotientGroup.eq_one_iff _).mp h1)

end CFSG.EvenSporadicStandard.HNRecog.Section3Model
