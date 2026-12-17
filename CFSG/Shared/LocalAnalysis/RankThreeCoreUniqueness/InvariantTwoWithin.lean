module

public import CFSG.GroupTheory.ABGLocalTools.Basic
public import CFSG.LocalAnalysis.RankThreeCoreUniqueness.InvariantTwoWithin

namespace CFSG.LocalAnalysis.RankThreeTheoremC
open CFSG.RankThreeCoreUniqueness.Helpers
open CFSG.ABGLocalTools
open Subgroup
variable {G : Type} [Group G] [Finite G]

public theorem isSylowOf_of_maximalInvariantTwoIn {q : ℕ} (hq : q.Prime) {Q Y A : Subgroup G}
    (hQ : IsPGroup q Q) (hQY : Q ≤ normalizer (Y : Set G)) (hY : q.Coprime (Nat.card Y))
    (hA : invariantTwoMaximalWithin Q Y A) : IsSylowOf 2 A Y := by
  classical
  let action := ambientSubgroupActionHom Q Y hQY
  have hAY := hA.1
  have hInternalGroup : IsPGroup 2 (A.subgroupOf Y) :=
    hA.2.1.of_equiv (Subgroup.subgroupOfEquivOfLe hAY).symm
  have hInvariant : ∀ actingElement : Q,
      (A.subgroupOf Y).map (action actingElement).toMonoidHom = A.subgroupOf Y :=
    (ambient_subgroup_action_invariant_iff Q Y A hQY hAY).mpr hA.2.2.1
  have hMaximal : ∀ larger : Subgroup Y, IsPGroup 2 larger →
      (∀ actingElement : Q, larger.map (action actingElement).toMonoidHom = larger) →
      A.subgroupOf Y ≤ larger → larger = A.subgroupOf Y := by
    intro larger hgroup hfixed hinclusion
    have himageInvariant := (ambient_subgroup_action_image_invariant_iff Q Y hQY larger).mp hfixed
    have himageLe : A ≤ larger.map Y.subtype := by
      have himage := Subgroup.map_mono (f := Y.subtype) hinclusion
      rwa [Subgroup.map_subgroupOf_eq_of_le hAY] at himage
    have hequal := hA.2.2.2 (larger.map Y.subtype) (Subgroup.map_subtype_le _)
      (hgroup.map Y.subtype) himageInvariant himageLe
    apply Subgroup.map_injective Y.subtype_injective
    rwa [Subgroup.map_subgroupOf_eq_of_le hAY]
  obtain ⟨S, hS⟩ := coprime_maximal_invariant_prime_subgroup_is_sylow action q hq hQ hY 2
    Nat.prime_two (A.subgroupOf Y) hInternalGroup hInvariant hMaximal
  refine ⟨S, ?_⟩
  rw [hS, Subgroup.map_subgroupOf_eq_of_le hAY]

end CFSG.LocalAnalysis.RankThreeTheoremC
