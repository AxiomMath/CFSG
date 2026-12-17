module

public import CFSG.LocalAnalysis.ComponentClassification.TwoActionZStarEscape
import CFSG.Mathlib.GroupTheory.Subgroup.Center
import CFSG.Mathlib.GroupTheory.Subgroup.Centralizer
import CFSG.Shared.Mathlib.GroupTheory.Subgroup.Center_2

public section

open CFSG.Open

namespace CFSG.ComponentClassification.ZStarTransport

theorem equiv {G H : Type*} [Group G] [Group H] [Finite G] [Finite H]
    (equivalence : G ≃* H) (hzstar : TwoActionZStarEscape.ZStar G) : TwoActionZStarEscape.ZStar H := by
  intro sylow element horder hcenter hisolated
  have hsurjective : Function.Surjective equivalence.symm.toMonoidHom := equivalence.symm.surjective
  let transported := sylow.mapSurjective (f := equivalence.symm.toMonoidHom) hsurjective
  have htransported : (transported : Subgroup G) = (sylow : Subgroup H).map equivalence.symm.toMonoidHom :=
    Sylow.coe_mapSurjective hsurjective sylow
  have hcenterBack : equivalence.symm element ∈
      (Subgroup.center (transported : Subgroup G)).map (transported : Subgroup G).subtype := by
    have hmap := Subgroup.mem_map_of_mem equivalence.symm.toMonoidHom hcenter
    rw [map_center_subtype_of_mulEquiv, ← htransported] at hmap
    exact hmap
  have horderBack : orderOf (equivalence.symm element) = 2 :=
    (orderOf_injective equivalence.symm.toMonoidHom equivalence.symm.injective element).trans horder
  have hisolatedBack : ∀ actor : G, actor * equivalence.symm element * actor⁻¹ ∈ (transported : Subgroup G) →
      actor * equivalence.symm element * actor⁻¹ = equivalence.symm element := by
    intro actor hactor
    have hmap : equivalence (actor * equivalence.symm element * actor⁻¹) ∈ (sylow : Subgroup H) := by
      rw [htransported, Subgroup.mem_map_equiv] at hactor
      exact hactor
    rw [map_mul, map_mul, map_inv, equivalence.apply_symm_apply] at hmap
    apply equivalence.injective
    rw [map_mul, map_mul, map_inv, equivalence.apply_symm_apply]
    exact hisolated (equivalence actor) hmap
  have hconclusion := hzstar transported (equivalence.symm element) horderBack hcenterBack hisolatedBack
  have hmap := congrArg (Subgroup.map equivalence.toMonoidHom) hconclusion
  rw [Subgroup.map_sup, map_centralizer_singleton_eq, equivalence.apply_symm_apply,
    OddCore.equiv_invariant equivalence] at hmap
  have htop : (⊤ : Subgroup G).map equivalence.toMonoidHom = ⊤ := by
    apply le_antisymm le_top
    intro member _
    exact Subgroup.mem_map.mpr ⟨equivalence.symm member, Subgroup.mem_top _, equivalence.apply_symm_apply member⟩
  exact hmap.trans htop

theorem subgroup_of_quotients {G : Type*} [Group G] [Finite G]
    (hquotient : ∀ subgroup : Subgroup G, ∀ normal : Subgroup subgroup, ∀ hnormal : normal.Normal,
      letI := hnormal
      TwoActionZStarEscape.ZStar (subgroup ⧸ normal)) :
    ∀ subgroup : Subgroup G, TwoActionZStarEscape.ZStar subgroup := by
  intro subgroup
  exact equiv (QuotientGroup.quotientBot (G := subgroup)) (hquotient subgroup ⊥ inferInstance)

end CFSG.ComponentClassification.ZStarTransport
