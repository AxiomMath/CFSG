module

public import CFSG.GH74.GLS.Basic
public import CFSG.GroupTheory.QuasisimpleCenterDivisibility
public import CFSG.GroupTheory.LocalCores.Components

public section

namespace CFSG.SecondGeneration

open Subgroup
open CFSG.GH74.GLS (oPrimeResidual)

variable {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]

theorem not_sylow_le_center_of_isQuasisimple (hG : IsQuasisimple G) (P : Sylow p G)
    (hpG : p ∣ Nat.card G) : ¬ (P : Subgroup G) ≤ center G := by
  intro hP
  let S : Sylow p (G ⧸ center G) :=
    P.mapSurjective (QuotientGroup.mk'_surjective (center G))
  have hS : (S : Subgroup (G ⧸ center G)) = ⊥ := by
    rw [Sylow.coe_mapSurjective, Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
    exact hP
  have hnot : ¬ p ∣ Nat.card (G ⧸ center G) := by
    simpa only [hS, Subgroup.index_bot] using S.not_dvd_index
  exact hnot (CFSG.dvd_card_quotient_center_of_quasisimple hG Fact.out hpG)

omit [Finite G] [Fact p.Prime] in
private theorem le_oPrimeResidual_of_isPGroup (P : Subgroup G) (hP : IsPGroup p P) :
    P ≤ oPrimeResidual p G := by
  intro x hx
  obtain ⟨k, hk⟩ := hP ⟨x, hx⟩
  apply Subgroup.subset_closure
  exact ⟨k, congrArg Subtype.val hk⟩

theorem oPrimeResidual_eq_top_of_isQuasisimple (hG : IsQuasisimple G)
    (hpG : p ∣ Nat.card G) : oPrimeResidual p G = ⊤ := by
  rcases LocalCores.quasisimple_normal_subgroups hG (GH74.GLS.IVK.oPrimeResidual_normal_gen p) with h | h
  · exact h
  · let P : Sylow p G := Sylow.nonempty.some
    exact False.elim (not_sylow_le_center_of_isQuasisimple hG P hpG
      ((le_oPrimeResidual_of_isPGroup (P : Subgroup G) P.isPGroup).trans h))

end CFSG.SecondGeneration
