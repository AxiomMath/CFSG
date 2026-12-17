module

public import CFSG.Open.LocalVocabulary
import CFSG.Mathlib.Algebra.Group.Subgroup.Basic

public section

open CFSG.Open
open CFSG.Open

namespace CFSG.RankThreeCoreUniqueness.Helpers

@[expose] def perfectResidual (G : Type*) [Group G] : Subgroup G := ⨅ index, Subgroup.derivedSeries G index

theorem finite_perfectResidual_eq_derivedSeries
    {G : Type*} [Group G] [Finite G] :
    ∃ index, perfectResidual G = Subgroup.derivedSeries G index := by
  classical
  obtain ⟨minimalGroup, hminimal⟩ := (Set.toFinite (Set.range (Subgroup.derivedSeries G))).exists_minimal
    ⟨Subgroup.derivedSeries G 0, ⟨0, rfl⟩⟩
  obtain ⟨index, rfl⟩ := hminimal.prop
  refine ⟨index, le_antisymm (iInf_le _ index) ?_⟩
  apply le_iInf
  intro otherIndex
  have hcommon : Subgroup.derivedSeries G (max index otherIndex) = Subgroup.derivedSeries G index :=
    hminimal.eq_of_le ⟨max index otherIndex, rfl⟩
      (Subgroup.derivedSeries_antitone G (le_max_left _ _))
  rw [← hcommon]
  exact Subgroup.derivedSeries_antitone G (le_max_right _ _)

theorem perfectResidual_characteristic
    {G : Type*} [Group G] : (perfectResidual G).Characteristic := by
  unfold perfectResidual
  infer_instance

theorem finite_perfectResidual_isPerfect
    {G : Type*} [Group G] [Finite G] : Group.IsPerfect (perfectResidual G) := by
  obtain ⟨index, hindex⟩ := finite_perfectResidual_eq_derivedSeries (G := G)
  have hnext : Subgroup.derivedSeries G (index + 1) = Subgroup.derivedSeries G index := by
    apply le_antisymm (Subgroup.derivedSeries_antitone G (Nat.le_succ index))
    rw [← hindex]
    exact iInf_le _ (index + 1)
  apply Subgroup.isPerfect_iff.mpr
  rw [hindex]
  rwa [Subgroup.derivedSeries_succ] at hnext

theorem finite_perfectResidual_surjects_to_perfect_image
    {G Image : Type*} [Group G] [Finite G] [Group Image] [Group.IsPerfect Image]
    (homomorphism : G →* Image) (hsurjective : Function.Surjective homomorphism) :
    Subgroup.map homomorphism (perfectResidual G) = ⊤ := by
  obtain ⟨index, hindex⟩ := finite_perfectResidual_eq_derivedSeries (G := G)
  have himage := Subgroup.derivedSeries_le_map_derivedSeries hsurjective index
  rw [Group.IsPerfect.derivedSeries_eq_top, ← hindex] at himage
  exact top_le_iff.mp himage

@[expose] def perfectResidualOf {G : Type*} [Group G] (overgroup : Subgroup G) : Subgroup G :=
  Subgroup.map overgroup.subtype (perfectResidual overgroup)

theorem perfectResidualOf_normalizer_contains
    {G : Type*} [Group G] (overgroup : Subgroup G) :
    Subgroup.normalizer (overgroup : Set G) ≤
      Subgroup.normalizer (perfectResidualOf overgroup : Set G) :=
  normalizer_le_normalizer_characteristic_map overgroup (perfectResidual overgroup)
    perfectResidual_characteristic

theorem finite_perfectResidualOf_isPerfect
    {G : Type*} [Group G] [Finite G] (overgroup : Subgroup G) :
    Group.IsPerfect (perfectResidualOf overgroup) := by
  have hinternal := finite_perfectResidual_isPerfect (G := overgroup)
  apply Subgroup.isPerfect_iff.mpr
  unfold perfectResidualOf
  rw [← Subgroup.map_commutator, Subgroup.isPerfect_iff.mp hinternal]

theorem normalizer_preimage_le_normalizer_perfectResidualOf
    {G Image : Type*} [Group G] [Group Image] (homomorphism : G →* Image)
    (imageGroup : Subgroup Image) :
    Subgroup.comap homomorphism (Subgroup.normalizer (imageGroup : Set Image)) ≤
      Subgroup.normalizer (perfectResidualOf (Subgroup.comap homomorphism imageGroup) : Set G) := by
  apply le_trans _ (perfectResidualOf_normalizer_contains _)
  intro element helement
  apply Subgroup.mem_normalizer_iff.mpr
  intro value
  change homomorphism value ∈ imageGroup ↔
    homomorphism (element * value * element⁻¹) ∈ imageGroup
  simpa only [map_mul, map_inv] using
    Subgroup.mem_normalizer_iff.mp helement (homomorphism value)

end CFSG.RankThreeCoreUniqueness.Helpers

end

namespace CFSG.OddStandard.Seitz77
open Subgroup
open CFSG.RankThreeCoreUniqueness.Helpers
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem prOf_le (H : Subgroup G) : perfectResidualOf H ≤ H := Subgroup.map_subtype_le _

end CFSG.OddStandard.Seitz77

namespace CFSG.OddStandard.Seitz77.CaseB45
open Subgroup
open CFSG.RankThreeCoreUniqueness.Helpers
variable {G : Type*} [Group G]

public theorem perfectResidualOf_le' (H : Subgroup G) : perfectResidualOf H ≤ H :=
  Subgroup.map_subtype_le _

end CFSG.OddStandard.Seitz77.CaseB45

namespace CFSG.OddStandard.Seitz77
open Subgroup
open CFSG.RankThreeCoreUniqueness.Helpers
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

public theorem prOf_perfect (H : Subgroup G) :
    ⁅perfectResidualOf H, perfectResidualOf H⁆ = perfectResidualOf H :=
  Subgroup.isPerfect_iff.mp (finite_perfectResidualOf_isPerfect H)

end CFSG.OddStandard.Seitz77

namespace CFSG.OddStandard.Seitz77.CaseB45
open Subgroup
open CFSG.RankThreeCoreUniqueness.Helpers
variable {G : Type*} [Group G]

public theorem _root_.CFSG.AGLEmbedding.le_perfectResidualOf_of_perfect' {H Q : Subgroup G} (hQH : Q ≤ H) (hQ : ⁅Q, Q⁆ = Q) :
    Q ≤ perfectResidualOf H := by
  have hQ' : ⁅Q.subgroupOf H, Q.subgroupOf H⁆ = Q.subgroupOf H := by
    apply Subgroup.map_injective H.subtype_injective
    rw [Subgroup.map_commutator, Subgroup.subgroupOf_map_subtype, inf_eq_left.2 hQH, hQ]
  have key : ∀ n : ℕ, Q.subgroupOf H ≤ Subgroup.derivedSeries H n := by
    intro n
    induction n with
    | zero => exact le_top
    | succ n ih =>
      rw [Subgroup.derivedSeries_succ]
      calc Q.subgroupOf H = ⁅Q.subgroupOf H, Q.subgroupOf H⁆ := hQ'.symm
        _ ≤ ⁅Subgroup.derivedSeries H n, Subgroup.derivedSeries H n⁆ := Subgroup.commutator_mono ih ih
  intro x hx
  refine ⟨⟨x, hQH hx⟩, ?_, rfl⟩
  show (⟨x, hQH hx⟩ : H) ∈ ⨅ index, Subgroup.derivedSeries H index
  rw [Subgroup.mem_iInf]
  intro n
  exact key n (Subgroup.mem_subgroupOf.2 hx)

end CFSG.OddStandard.Seitz77.CaseB45

namespace CFSG.GH74.Generic.S1
open CFSG
open Subgroup
open CFSG.RankThreeCoreUniqueness.Helpers (perfectResidualOf finite_perfectResidual_surjects_to_perfect_image normalizer_preimage_le_normalizer_perfectResidualOf)

public theorem _root_.CFSG.QuasithinUnique.Id2519.HSAut.commutator_perfectResidualOf {A : Type*} [Group A] [Finite A] (H : Subgroup A) :
    ⁅perfectResidualOf H, perfectResidualOf H⁆ = perfectResidualOf H :=
  Subgroup.isPerfect_iff.mp (CFSG.RankThreeCoreUniqueness.Helpers.finite_perfectResidualOf_isPerfect H)

end CFSG.GH74.Generic.S1
