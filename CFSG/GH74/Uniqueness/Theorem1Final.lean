module

public import CFSG.GH74.Uniqueness.Theorem1
public import CFSG.GH74.Uniqueness.Section4CoverRigid

public section

namespace CFSG.GH74.Uniqueness

open Subgroup

theorem benderFacts
    : BenderFacts := ⟨benderCoverRigid, benderOuterInvolution⟩

variable {X : Type} [Group X] [Finite X] {Z : Set X} {M : Subgroup X}

theorem ZDSetup.theorem1_unconditional
    (S : ZDSetup X Z M) :
    IsSimpleGroup X ∧ IsStronglyZEmbedded Z M ∧ (∃ z ∈ Z, Z = {y : X | IsConj z y}) ∧
      ∀ z ∈ Z, IsCentralInvolution z :=
  S.theorem1 benderFacts

end CFSG.GH74.Uniqueness

end

namespace CFSG.GH74.Uniqueness
open Subgroup
variable {X : Type} [Group X] [Finite X] {Z : Set X} {M : Subgroup X}

public theorem ZDSetup.sec126_centralizer_singleton_ne_top
    (S : ZDSetup X Z M) {v : X} (hv : v ≠ 1) :
    centralizer ({v} : Set X) ≠ ⊤ := by
  intro htop
  have hsimple : IsSimpleGroup X := S.theorem1_unconditional.1
  have hvc : v ∈ center X := by
    rw [Subgroup.mem_center_iff]
    intro g
    have : g ∈ centralizer ({v} : Set X) := htop ▸ mem_top g
    exact Subgroup.mem_centralizer_singleton_iff.mp this
  rcases hsimple.eq_bot_or_eq_top_of_normal (center X) with hb | ht
  · exact hv (by simpa [hb] using hvc)
  · obtain ⟨z, hz, hzM⟩ := S.exists_mem_inter
    have hzc : z ∈ center X := ht ▸ mem_top z
    have hcz : centralizer ({z} : Set X) = ⊤ := by
      refine eq_top_iff.mpr fun g _ => ?_
      rw [Subgroup.mem_centralizer_singleton_iff]
      exact Subgroup.mem_center_iff.mp hzc g
    have hle := S.prodDisc.centralizer_le_of_mem hz hzM
    rw [hcz] at hle
    exact S.prodDisc.ne_top (top_le_iff.mp hle)

end CFSG.GH74.Uniqueness
