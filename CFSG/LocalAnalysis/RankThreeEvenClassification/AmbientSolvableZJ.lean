module

public import CFSG.LocalAnalysis.RankThreeEvenClassification.SolvableZJFactorization
import CFSG.Mathlib.Algebra.Group.Subgroup.Map

public section

namespace CFSG.RankThreeEvenClassification.Helpers

universe u

theorem thompsonCenterOf_ne_bot_of_pSubgroup {G : Type u} [Group G] [Finite G]
    (prime : ℕ) (hprime : prime.Prime) (subgroup : Subgroup G)
    (hpgroup : IsPGroup prime subgroup) (hne : subgroup ≠ ⊥) : thompsonCenterOf subgroup ≠ ⊥ := by
  have : Nontrivial subgroup := (Subgroup.nontrivial_iff_ne_bot subgroup).mpr hne
  have hcenterNe := thompsonOrderCenter_ne_bot_of_pGroup subgroup prime hprime hpgroup
  exact fun heq => hcenterNe ((Subgroup.map_eq_bot_iff_of_injective
    (thompsonOrderCenter subgroup) subgroup.subtype_injective).mp heq)

theorem thompsonCenterOf_internal_ambient {G : Type u} [Group G] [Finite G]
    (overgroup : Subgroup G) (subgroup : Subgroup overgroup) :
    (thompsonCenterOf subgroup).map overgroup.subtype =
      thompsonCenterOf (subgroup.map overgroup.subtype) := by
  exact (thompsonCenterOf_map_of_injective_restriction overgroup.subtype subgroup
    (overgroup.subtype_injective.comp subgroup.subtype_injective)).symm

theorem ambient_solvable_zj_normalizer_factorization_sup {G : Type u} [Group G] [Finite G]
    (prime : ℕ) (hprime : prime.Prime) (hlarge : 5 ≤ prime)
    (overgroup : Subgroup G) [Group.IsSolvable overgroup] (sylow : Sylow prime overgroup) :
    (primeComplementCore overgroup prime).map overgroup.subtype ⊔
      (overgroup ⊓ Subgroup.normalizer
        (thompsonCenterOf ((sylow : Subgroup overgroup).map overgroup.subtype) : Set G)) = overgroup := by
  have hfactor := congrArg (fun subgroup : Subgroup overgroup => subgroup.map overgroup.subtype)
    (solvable_zj_normalizer_factorization_sup prime hprime hlarge sylow)
  rw [Subgroup.map_sup, subgroup_normalizer_map, thompsonCenterOf_internal_ambient] at hfactor
  have htopMap : (⊤ : Subgroup overgroup).map overgroup.subtype = overgroup := by
    ext member
    exact ⟨fun ⟨preimage, _, heq⟩ => heq ▸ preimage.property,
      fun hmember => ⟨⟨member, hmember⟩, Subgroup.mem_top _, rfl⟩⟩
  rwa [htopMap] at hfactor

end CFSG.RankThreeEvenClassification.Helpers
