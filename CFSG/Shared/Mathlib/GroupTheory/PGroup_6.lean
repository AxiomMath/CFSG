module

public import Mathlib.GroupTheory.Sylow
import CFSG.Mathlib.GroupTheory.PGroup

namespace CFSG.DisconnectedInvolutionGraph.Helpers
variable {G : Type*} {K : Type*} [Group G] [Group K] [Finite G]

public theorem odd_kernel_sylow_equiv (hom : G →* K) (hsurjective : Function.Surjective hom)
    (hodd : Odd (Nat.card hom.ker)) (sylow : Sylow 2 G) :
    Nonempty ((sylow : Subgroup G) ≃* (sylow.mapSurjective hsurjective : Subgroup K)) := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let image := sylow.mapSurjective hsurjective
  let restricted := hom.comp (sylow : Subgroup G).subtype
  let targetHom : (sylow : Subgroup G) →* (image : Subgroup K) :=
    restricted.codRestrict (image : Subgroup K) (by
      intro element
      change hom element.val ∈ (image : Subgroup K)
      rw [show (image : Subgroup K) = (sylow : Subgroup G).map hom from
        Sylow.coe_mapSurjective hsurjective sylow]
      exact Subgroup.mem_map.mpr ⟨element, element.property, rfl⟩)
  have hinjective : Function.Injective targetHom := by
    intro first second hequal
    exact odd_kernel_two_subgroup_injective hom hodd (sylow : Subgroup G)
      sylow.isPGroup (congrArg Subtype.val hequal)
  have hsurjectiveTarget : Function.Surjective targetHom := by
    intro target
    have hmem : target.val ∈ (sylow : Subgroup G).map hom := by
      rw [← Sylow.coe_mapSurjective hsurjective sylow]
      exact target.property
    obtain ⟨element, helement, hequal⟩ := Subgroup.mem_map.mp hmem
    exact ⟨⟨element, helement⟩, Subtype.ext hequal⟩
  exact ⟨MulEquiv.ofBijective targetHom ⟨hinjective, hsurjectiveTarget⟩⟩

end CFSG.DisconnectedInvolutionGraph.Helpers

namespace CFSG.SignalizerFunctor.Helpers
open scoped commutatorElement
universe groupUniverse
variable {GroupType : Type groupUniverse} [Group GroupType] [Finite GroupType]

public theorem pgroup_maximal_subgroup_index (prime : ℕ) (prime_prime : prime.Prime)
    (pgroup : IsPGroup prime GroupType) (maximal : Subgroup GroupType) (coatom : IsCoatom maximal) :
    maximal.index = prime := by
  let : Fact prime.Prime := ⟨prime_prime⟩
  let _normal := pGroup_coatom_normal prime prime_prime pgroup maximal coatom
  let projection := QuotientGroup.mk' maximal
  let _nontrivial : Nontrivial (GroupType ⧸ maximal) := QuotientGroup.nontrivial_iff.mpr coatom.ne_top
  have quotient_pgroup := pgroup.to_quotient maximal
  have divides : prime ∣ Nat.card (GroupType ⧸ maximal) := by
    rcases quotient_pgroup.card_eq_or_dvd with cardinality | divides
    · exact ((not_subsingleton (α := GroupType ⧸ maximal))
        (Nat.card_eq_one_iff_unique.mp cardinality).1).elim
    · exact divides
  obtain ⟨subgroup, subgroup_card⟩ := Sylow.exists_subgroup_card_pow_prime prime
    (n := 1) (by simpa only [pow_one] using divides)
  have preimage_contains : maximal ≤ subgroup.comap projection := by
    simpa only [projection, QuotientGroup.ker_mk'] using Subgroup.ker_le_comap projection subgroup
  have preimage_top : subgroup.comap projection = ⊤ := by
    by_contra not_top
    have equal := (coatom.ne_top_iff_eq preimage_contains).mp not_top
    have mapped := congrArg (Subgroup.map projection) equal
    rw [Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective maximal)] at mapped
    have maximal_image : maximal.map projection = ⊥ := by
      apply (Subgroup.map_eq_bot_iff maximal).mpr
      dsimp only [projection]
      rw [QuotientGroup.ker_mk']
    rw [maximal_image] at mapped
    have cardinality := congrArg (fun target : Subgroup (GroupType ⧸ maximal) => Nat.card target) mapped
    rw [subgroup_card, Subgroup.card_bot, pow_one] at cardinality
    exact prime_prime.ne_one cardinality
  have subgroup_top : subgroup = ⊤ := by
    apply Subgroup.comap_injective (QuotientGroup.mk'_surjective maximal)
    simpa only [Subgroup.comap_top] using preimage_top
  rw [Subgroup.index_eq_card]
  rw [subgroup_top, Subgroup.card_top, pow_one] at subgroup_card
  exact subgroup_card

end CFSG.SignalizerFunctor.Helpers
