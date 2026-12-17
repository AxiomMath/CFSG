module

public import Mathlib.GroupTheory.Solvable
public import Mathlib.GroupTheory.GroupAction.ConjAct

public section

namespace CFSG.ComponentClassification.CatalogueBDerivedNormalSection

universe u v

variable {E : Type u} [Group E]

@[expose] def derivedNormalSubgroup (N : Subgroup E) : Subgroup E :=
  (commutator N).map N.subtype

theorem derivedNormalSubgroup_eq (N : Subgroup E) :
    derivedNormalSubgroup N = ⁅N, N⁆ :=
  N.map_subtype_commutator

theorem derivedNormalSubgroup_le (N : Subgroup E) :
    derivedNormalSubgroup N ≤ N := by
  rw [derivedNormalSubgroup_eq]
  exact N.commutator_le_self

instance derivedNormalSubgroupNormal (N : Subgroup E) [N.Normal] :
    (derivedNormalSubgroup N).Normal := by
  unfold derivedNormalSubgroup
  infer_instance

@[expose] def sectionDenominator (N Z : Subgroup E) :
    Subgroup (derivedNormalSubgroup N) :=
  Z.subgroupOf (derivedNormalSubgroup N)

theorem mem_sectionDenominator_iff (N Z : Subgroup E)
    (h : derivedNormalSubgroup N) :
    h ∈ sectionDenominator N Z ↔ (h : E) ∈ Z :=
  Iff.rfl

instance sectionDenominatorNormal (N Z : Subgroup E) [Z.Normal] :
    (sectionDenominator N Z).Normal := by
  unfold sectionDenominator
  infer_instance

theorem sectionDenominator_map (N Z : Subgroup E) (hZ : Z ≤ derivedNormalSubgroup N) :
    (sectionDenominator N Z).map (derivedNormalSubgroup N).subtype = Z := by
  ext z
  constructor
  · rintro ⟨h, hh, rfl⟩
    exact hh
  · intro hz
    exact ⟨⟨z, hZ hz⟩, hz, rfl⟩

abbrev Section (N Z : Subgroup E) :=
  derivedNormalSubgroup N ⧸ sectionDenominator N Z

@[expose] def sectionProjection (N Z : Subgroup E) [Z.Normal] :
    derivedNormalSubgroup N →* Section N Z :=
  QuotientGroup.mk' (sectionDenominator N Z)

theorem sectionProjection_surjective (N Z : Subgroup E) [Z.Normal] :
    Function.Surjective (sectionProjection N Z) :=
  QuotientGroup.mk'_surjective (sectionDenominator N Z)

theorem sectionProjection_kernel (N Z : Subgroup E) [Z.Normal] :
    (sectionProjection N Z).ker = sectionDenominator N Z :=
  QuotientGroup.ker_mk' (sectionDenominator N Z)

theorem derivedSeries_range_transport {G : Type v} [Group G] (f : E →* G) (r : ℕ) :
    (Subgroup.derivedSeries E r).map f =
      (Subgroup.derivedSeries f.range r).map f.range.subtype := by
  have h := congrArg (Subgroup.map f.range.subtype)
    (Subgroup.map_derivedSeries_eq (MonoidHom.rangeRestrict_surjective f) r)
  simpa only [Subgroup.map_map, MonoidHom.subtype_comp_rangeRestrict] using h

theorem derivedSeries_le_normal_of_quotient (N : Subgroup E) [N.Normal] (r : ℕ)
    (hquotient : Subgroup.derivedSeries (E ⧸ N) r = ⊥) :
    Subgroup.derivedSeries E r ≤ N := by
  have hmap : (Subgroup.derivedSeries E r).map (QuotientGroup.mk' N) = ⊥ := by
    rw [Subgroup.map_derivedSeries_eq (QuotientGroup.mk'_surjective N) r, hquotient]
  simpa only [QuotientGroup.ker_mk'] using
    (Subgroup.map_eq_bot_iff (Subgroup.derivedSeries E r)).mp hmap

theorem derivedSeries_succ_le_derivedNormalSubgroup (N : Subgroup E) [N.Normal] (r : ℕ)
    (hquotient : Subgroup.derivedSeries (E ⧸ N) r = ⊥) :
    Subgroup.derivedSeries E (r + 1) ≤ derivedNormalSubgroup N := by
  rw [Subgroup.derivedSeries_succ, derivedNormalSubgroup_eq]
  exact Subgroup.commutator_mono
    (derivedSeries_le_normal_of_quotient N r hquotient)
    (derivedSeries_le_normal_of_quotient N r hquotient)

end CFSG.ComponentClassification.CatalogueBDerivedNormalSection

end

namespace CFSG.ClassicalInvolution.Asc77.T7T
set_option linter.unusedSectionVars false
variable {G : Type} [Group G] [Finite G]

public theorem comm_of_sq_eq_one {A : Subgroup G} (hA : ∀ x ∈ A, x * x = 1) {x y : G} (hx : x ∈ A)
    (hy : y ∈ A) : x * y = y * x := by
  have h1 := hA (x * y) (A.mul_mem hx hy)
  have h2 := hA x hx
  have h3 := hA y hy
  have hxi : x⁻¹ = x := inv_eq_of_mul_eq_one_right h2
  have hyi : y⁻¹ = y := inv_eq_of_mul_eq_one_right h3
  have h4 : (x * y)⁻¹ = x * y := inv_eq_of_mul_eq_one_right h1
  rw [mul_inv_rev, hxi, hyi] at h4
  exact h4.symm

end CFSG.ClassicalInvolution.Asc77.T7T

namespace CFSG.LocalAnalysis.GLTheoremA.S8.HNRows
open scoped Pointwise commutatorElement
variable {Y : Type} [Group Y] [Finite Y]

omit [Finite Y] in
public theorem le_of_simple {S K : Subgroup Y} (hS : IsSimpleGroup S)
    (hKn : ∀ g ∈ S, ∀ k ∈ K, g * k * g⁻¹ ∈ K) {x : Y} (hxS : x ∈ S) (hxK : x ∈ K) (hx1 : x ≠ 1) :
    S ≤ K := by
  have hN : (K.subgroupOf S).Normal := ⟨fun n hn g => by
    rw [Subgroup.mem_subgroupOf] at hn ⊢
    simpa using hKn g g.2 n hn⟩
  have := hS
  have := hN
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (K.subgroupOf S) with h | h
  · exfalso
    have : (⟨x, hxS⟩ : S) ∈ K.subgroupOf S := Subgroup.mem_subgroupOf.2 hxK
    rw [h, Subgroup.mem_bot] at this
    exact hx1 (congrArg Subtype.val this)
  · intro s hs
    have : (⟨s, hs⟩ : S) ∈ K.subgroupOf S := by rw [h]; trivial
    exact Subgroup.mem_subgroupOf.1 this

end CFSG.LocalAnalysis.GLTheoremA.S8.HNRows

namespace CFSG.GH74.Generic.BProg.B3.S3Sec29D5
open Subgroup
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G] {y : G}

omit [Finite G] in
public theorem map_conj_centralizer {g : G} (hg : g ∈ centralizer ({y} : Set G)) :
    (centralizer ({y} : Set G)).map (MulAut.conj g).toMonoidHom = centralizer ({y} : Set G) :=
  Subgroup.mem_normalizer_iff_map_conj_eq.mp (Subgroup.le_normalizer hg)

end CFSG.GH74.Generic.BProg.B3.S3Sec29D5

namespace CFSG.Quasithin.H13.S125BetaJ4

public theorem eq_bot_of_perfect {R : Type*} [Group R] [hs : Group.IsSolvable R]
    (h : ⁅(⊤ : Subgroup R), (⊤ : Subgroup R)⁆ = ⊤) : (⊤ : Subgroup R) = ⊥ := by
  obtain ⟨n, hn⟩ := hs.solvable
  have hall : ∀ k, Subgroup.derivedSeries R k = ⊤ := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [Subgroup.derivedSeries_succ, ih]; exact h
  rw [← hall n, hn]

end CFSG.Quasithin.H13.S125BetaJ4

namespace CFSG.ClassicalInvolution.Asc77.T7A
variable {G : Type} [Group G] [Finite G] [IsSimpleGroup G]

omit [Finite G] in
public theorem eq_one_of_central {c : G} (hnc : ∃ x y : G, x * y ≠ y * x) (hc : ∀ g : G, g * c = c * g) :
    c = 1 := by
  by_contra hc1
  have : (Subgroup.zpowers c).Normal := ⟨fun n hn g => by
    obtain ⟨k, rfl⟩ := hn
    have h1 : g * c ^ k = c ^ k * g := (Commute.zpow_right (show Commute g c from hc g) k).eq
    show g * c ^ k * g⁻¹ ∈ Subgroup.zpowers c
    rw [h1, mul_inv_cancel_right]
    exact Subgroup.zpow_mem _ (Subgroup.mem_zpowers c) k⟩
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.zpowers c) with h | h
  · exact hc1 (Subgroup.zpowers_eq_bot.mp h)
  · obtain ⟨x, y, hxy⟩ := hnc
    have hx : x ∈ Subgroup.zpowers c := h ▸ Subgroup.mem_top x
    have hy : y ∈ Subgroup.zpowers c := h ▸ Subgroup.mem_top y
    obtain ⟨m, rfl⟩ := hx
    obtain ⟨n, rfl⟩ := hy
    exact hxy (Commute.zpow_zpow_self c m n).eq

end CFSG.ClassicalInvolution.Asc77.T7A
