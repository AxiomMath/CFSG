module

public import Mathlib
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import CFSG.LocalAnalysis.ComponentClassification.Layer
public import CFSG.LocalAnalysis.ComponentClassification.TwoResidual
public import CFSG.LocalAnalysis.ComponentClassification.CentralExtensions
import CFSG.Mathlib.GroupTheory.Subgroup.Centralizer

public section

open scoped commutatorElement

namespace CFSG.ComponentClassification.FixedCommutingProduct

@[expose] def fixedSubgroup {G : Type*} [Group G] (automorphism : MulAut G) : Subgroup G :=
  automorphism.toMonoidHom.eqLocus (MonoidHom.id G)

theorem inf_le_center {G : Type*} [Group G] (left right : Subgroup G)
    (hcommutes : ⁅left, right⁆ = ⊥) (hcover : left ⊔ right = ⊤) :
    left ⊓ right ≤ Subgroup.center G := by
  have hleftCentralizes := Subgroup.commutator_eq_bot_iff_le_centralizer.mp hcommutes
  have hrightCentralizes := Subgroup.le_centralizer_iff.mp hleftCentralizes
  intro element hmem
  have hcentralizer : left ⊔ right ≤ Subgroup.centralizer ({element} : Set G) := by
    apply sup_le
    · intro member hmember
      apply Subgroup.mem_centralizer_iff.mpr
      intro central hcentral
      rw [Set.mem_singleton_iff.mp hcentral]
      exact (Subgroup.mem_centralizer_iff.mp (hrightCentralizes hmem.2) member hmember).symm
    · intro member hmember
      apply Subgroup.mem_centralizer_iff.mpr
      intro central hcentral
      rw [Set.mem_singleton_iff.mp hcentral]
      exact (Subgroup.mem_centralizer_iff.mp (hleftCentralizes hmem.1) member hmember).symm
  rw [hcover] at hcentralizer
  apply Subgroup.mem_center_iff.mpr
  intro other
  exact (Subgroup.mem_centralizer_iff.mp (hcentralizer (Subgroup.mem_top other)) element
    (Set.mem_singleton element)).symm

theorem displacement_mem_inf {G : Type*} [Group G] (left right : Subgroup G)
    (automorphism : MulAut G)
    (hleftInvariant : left.map automorphism.toMonoidHom = left)
    (hrightInvariant : right.map automorphism.toMonoidHom = right)
    (leftMember rightMember : G) (hleftMember : leftMember ∈ left)
    (hrightMember : rightMember ∈ right)
    (hfixed : automorphism (leftMember * rightMember) = leftMember * rightMember) :
    leftMember⁻¹ * automorphism leftMember ∈ left ⊓ right := by
  have hleftImage : automorphism leftMember ∈ left := by
    rw [← hleftInvariant]
    exact Subgroup.mem_map_of_mem automorphism.toMonoidHom hleftMember
  have hrightImage : automorphism rightMember ∈ right := by
    rw [← hrightInvariant]
    exact Subgroup.mem_map_of_mem automorphism.toMonoidHom hrightMember
  have hdisplacement : leftMember⁻¹ * automorphism leftMember =
      rightMember * (automorphism rightMember)⁻¹ := by
    rw [map_mul] at hfixed
    calc
      leftMember⁻¹ * automorphism leftMember =
          leftMember⁻¹ * (automorphism leftMember * automorphism rightMember) *
            (automorphism rightMember)⁻¹ := by group
      _ = rightMember * (automorphism rightMember)⁻¹ := by rw [hfixed]; group
  exact ⟨left.mul_mem (left.inv_mem hleftMember) hleftImage,
    by rw [hdisplacement]; exact right.mul_mem hrightMember (right.inv_mem hrightImage)⟩

theorem fixed_sup_of_disjoint {G : Type*} [Group G] (left right : Subgroup G)
    [left.Normal] (hdisjoint : Disjoint left right) (automorphism : MulAut G)
    (hleftInvariant : left.map automorphism.toMonoidHom = left)
    (hrightInvariant : right.map automorphism.toMonoidHom = right) :
    (left ⊔ right) ⊓ fixedSubgroup automorphism =
      (left ⊓ fixedSubgroup automorphism) ⊔ (right ⊓ fixedSubgroup automorphism) := by
  apply le_antisymm
  · intro member hmember
    obtain ⟨leftMember, hleftMember, rightMember, hrightMember, rfl⟩ :=
      Subgroup.mem_sup_of_normal_left.mp hmember.1
    have hdisplacement := displacement_mem_inf left right automorphism hleftInvariant
      hrightInvariant leftMember rightMember hleftMember hrightMember hmember.2
    rw [hdisjoint.eq_bot, Subgroup.mem_bot] at hdisplacement
    have hleftFixed : automorphism leftMember = leftMember :=
      (inv_mul_eq_one.mp hdisplacement).symm
    have hrightFixed : automorphism rightMember = rightMember := by
      have hfixed : automorphism (leftMember * rightMember) = leftMember * rightMember := hmember.2
      rw [map_mul, hleftFixed] at hfixed
      exact mul_left_cancel hfixed
    exact Subgroup.mul_mem_sup ⟨hleftMember, hleftFixed⟩ ⟨hrightMember, hrightFixed⟩
  · exact sup_le (inf_le_inf_right _ le_sup_left) (inf_le_inf_right _ le_sup_right)

theorem commutator_mul_mul {G : Type*} [Group G] (left right : Subgroup G)
    (hcommutes : ⁅left, right⁆ = ⊥) (leftFirst leftSecond : left) (rightFirst rightSecond : right) :
    ⁅leftFirst.val * rightFirst.val, leftSecond.val * rightSecond.val⁆ =
      ⁅leftFirst.val, leftSecond.val⁆ * ⁅rightFirst.val, rightSecond.val⁆ := by
  have hcentralizer := Subgroup.commutator_eq_bot_iff_le_centralizer.mp hcommutes
  let product := left.subtype.noncommCoprod right.subtype
    (fun leftMember rightMember =>
      (Subgroup.mem_centralizer_iff.mp (hcentralizer leftMember.property)
        rightMember.val rightMember.property).symm)
  exact (map_commutatorElement product (leftFirst, rightFirst) (leftSecond, rightSecond)).symm

theorem derived_fixed_of_cover {G : Type*} [Group G] (left right : Subgroup G)
    [left.Normal] (hcommutes : ⁅left, right⁆ = ⊥) (hcover : left ⊔ right = ⊤)
    (automorphism : MulAut G)
    (hleftInvariant : left.map automorphism.toMonoidHom = left)
    (hrightInvariant : right.map automorphism.toMonoidHom = right) :
    ⁅fixedSubgroup automorphism, fixedSubgroup automorphism⁆ ≤
      (left ⊓ fixedSubgroup automorphism) ⊔ (right ⊓ fixedSubgroup automorphism) := by
  apply Subgroup.commutator_le.mpr
  intro first hfirst second hsecond
  have hfirstProduct : first ∈ left ⊔ right := by rw [hcover]; exact Subgroup.mem_top _
  have hsecondProduct : second ∈ left ⊔ right := by rw [hcover]; exact Subgroup.mem_top _
  obtain ⟨leftFirst, hleftFirst, rightFirst, hrightFirst, rfl⟩ :=
    Subgroup.mem_sup_of_normal_left.mp hfirstProduct
  obtain ⟨leftSecond, hleftSecond, rightSecond, hrightSecond, rfl⟩ :=
    Subgroup.mem_sup_of_normal_left.mp hsecondProduct
  have hfixedFirst : automorphism (leftFirst * rightFirst) = leftFirst * rightFirst := hfirst
  have hfixedSecond : automorphism (leftSecond * rightSecond) = leftSecond * rightSecond := hsecond
  have hcentral := inf_le_center left right hcommutes hcover
  have hleftFirstCentral := hcentral (displacement_mem_inf left right automorphism
    hleftInvariant hrightInvariant leftFirst rightFirst hleftFirst hrightFirst hfixedFirst)
  have hleftSecondCentral := hcentral (displacement_mem_inf left right automorphism
    hleftInvariant hrightInvariant leftSecond rightSecond hleftSecond hrightSecond hfixedSecond)
  have hcommutesReverse : ⁅right, left⁆ = ⊥ := by rwa [Subgroup.commutator_comm]
  have hfirstReverse : automorphism (rightFirst * leftFirst) = rightFirst * leftFirst := by
    have heq := Subgroup.mem_centralizer_iff.mp
      (Subgroup.commutator_eq_bot_iff_le_centralizer.mp hcommutes hleftFirst) rightFirst hrightFirst
    rwa [heq]
  have hsecondReverse : automorphism (rightSecond * leftSecond) = rightSecond * leftSecond := by
    have heq := Subgroup.mem_centralizer_iff.mp
      (Subgroup.commutator_eq_bot_iff_le_centralizer.mp hcommutes hleftSecond) rightSecond hrightSecond
    rwa [heq]
  have hrightFirstCentral := (inf_le_center right left hcommutesReverse
    ((sup_comm right left).trans hcover)) (displacement_mem_inf right left automorphism
      hrightInvariant hleftInvariant rightFirst leftFirst hrightFirst hleftFirst hfirstReverse)
  have hrightSecondCentral := (inf_le_center right left hcommutesReverse
    ((sup_comm right left).trans hcover)) (displacement_mem_inf right left automorphism
      hrightInvariant hleftInvariant rightSecond leftSecond hrightSecond hleftSecond hsecondReverse)
  have hfixedCommutator : ∀ firstMember secondMember : G,
      firstMember⁻¹ * automorphism firstMember ∈ Subgroup.center G →
      secondMember⁻¹ * automorphism secondMember ∈ Subgroup.center G →
        automorphism ⁅firstMember, secondMember⁆ = ⁅firstMember, secondMember⁆ := by
    intro firstMember secondMember hfirstCentral hsecondCentral
    rw [map_commutatorElement]
    have hfirstFactor : automorphism firstMember =
        firstMember * (firstMember⁻¹ * automorphism firstMember) := by group
    have hsecondFactor : automorphism secondMember =
        secondMember * (secondMember⁻¹ * automorphism secondMember) := by group
    conv_lhs => rw [hfirstFactor, hsecondFactor]
    exact (CentralExtensions.commutator_mul_center_left _ _ _ hfirstCentral).trans
      (commutatorElement_mul_of_mem_center _ _ _ hsecondCentral)
  have hleftCommutator : ⁅leftFirst, leftSecond⁆ ∈ left ⊓ fixedSubgroup automorphism :=
    ⟨(Subgroup.commutator_le_self left)
      (Subgroup.commutator_mem_commutator hleftFirst hleftSecond),
      hfixedCommutator leftFirst leftSecond hleftFirstCentral hleftSecondCentral⟩
  have hrightCommutator : ⁅rightFirst, rightSecond⁆ ∈ right ⊓ fixedSubgroup automorphism :=
    ⟨(Subgroup.commutator_le_self right)
      (Subgroup.commutator_mem_commutator hrightFirst hrightSecond),
      hfixedCommutator rightFirst rightSecond hrightFirstCentral hrightSecondCentral⟩
  rw [commutator_mul_mul left right hcommutes (⟨leftFirst, hleftFirst⟩ : left)
    (⟨leftSecond, hleftSecond⟩ : left) (⟨rightFirst, hrightFirst⟩ : right)
      (⟨rightSecond, hrightSecond⟩ : right)]
  exact Subgroup.mul_mem_sup hleftCommutator hrightCommutator

theorem derived_fixed {G : Type*} [Group G] (left right : Subgroup G)
    (hcommutes : ⁅left, right⁆ = ⊥) (automorphism : MulAut G)
    (hleftInvariant : left.map automorphism.toMonoidHom = left)
    (hrightInvariant : right.map automorphism.toMonoidHom = right) :
    ⁅(left ⊔ right) ⊓ fixedSubgroup automorphism,
      (left ⊔ right) ⊓ fixedSubgroup automorphism⁆ ≤
        (left ⊓ fixedSubgroup automorphism) ⊔ (right ⊓ fixedSubgroup automorphism) := by
  let product := left ⊔ right
  have hproductInvariant : product.map automorphism.toMonoidHom = product := by
    rw [Subgroup.map_sup, hleftInvariant, hrightInvariant]
  let productAutomorphism : MulAut product :=
    (automorphism.subgroupMap product).trans (MulEquiv.subgroupCongr hproductInvariant)
  let localLeft := left.subgroupOf product
  let localRight := right.subgroupOf product
  have hleftMap : localLeft.map product.subtype = left := Subgroup.map_subgroupOf_eq_of_le le_sup_left
  have hrightMap : localRight.map product.subtype = right := Subgroup.map_subgroupOf_eq_of_le le_sup_right
  have hlocalCommutator : ⁅localLeft, localRight⁆ = ⊥ := by
    apply (Subgroup.map_eq_bot_iff_of_injective _ product.subtype_injective).mp
    rw [Subgroup.map_commutator, hleftMap, hrightMap]
    exact hcommutes
  let : localLeft.Normal := by
    apply Subgroup.normal_subgroupOf_iff_le_normalizer_inf.mpr
    rw [inf_eq_left.mpr (le_sup_left : left ≤ product)]
    apply sup_le Subgroup.le_normalizer
    exact (Subgroup.le_centralizer_iff.mp
      (Subgroup.commutator_eq_bot_iff_le_centralizer.mp hcommutes)).trans
        (Subgroup.centralizer_le_normalizer _)
  have hlocalCover : localLeft ⊔ localRight = ⊤ := by
    apply Subgroup.map_injective product.subtype_injective
    rw [Subgroup.map_sup, hleftMap, hrightMap]
    ext element
    constructor
    · intro hmem
      exact ⟨⟨element, hmem⟩, Subgroup.mem_top _, rfl⟩
    · rintro ⟨member, _, rfl⟩
      exact member.property
  have hlocalInvariant : ∀ subgroup : Subgroup G,
      subgroup.map automorphism.toMonoidHom = subgroup →
        (subgroup.subgroupOf product).map productAutomorphism.toMonoidHom =
          subgroup.subgroupOf product := by
    intro subgroup hinvariant
    ext element
    constructor
    · rintro ⟨lift, hlift, rfl⟩
      have hmem := Subgroup.mem_map_of_mem automorphism.toMonoidHom hlift
      rwa [hinvariant] at hmem
    · intro hmem
      have hinverse : automorphism.symm element.val ∈ subgroup := by
        rw [← hinvariant] at hmem
        obtain ⟨lift, hlift, hvalue⟩ := Subgroup.mem_map.mp hmem
        change automorphism lift = element.val at hvalue
        have heq : automorphism.symm element.val = lift := by rw [← hvalue]; simp
        exact heq ▸ hlift
      exact ⟨productAutomorphism.symm element, hinverse,
        productAutomorphism.apply_symm_apply element⟩
  have hlocalDerived := derived_fixed_of_cover localLeft localRight hlocalCommutator hlocalCover
    productAutomorphism (hlocalInvariant left hleftInvariant) (hlocalInvariant right hrightInvariant)
  have hfixedMap : (fixedSubgroup productAutomorphism).map product.subtype =
      product ⊓ fixedSubgroup automorphism := by
    ext element
    constructor
    · rintro ⟨lift, hlift, rfl⟩
      exact ⟨lift.property, congrArg Subtype.val hlift⟩
    · rintro ⟨hproduct, hfixed⟩
      exact ⟨⟨element, hproduct⟩, Subtype.ext hfixed, rfl⟩
  have hleftFixedMap : (localLeft ⊓ fixedSubgroup productAutomorphism).map product.subtype =
      left ⊓ fixedSubgroup automorphism := by
    rw [Subgroup.map_inf _ _ _ product.subtype_injective, hleftMap, hfixedMap]
    exact (inf_assoc left product (fixedSubgroup automorphism)).symm.trans
      (congrArg (fun subgroup : Subgroup G =>
      subgroup ⊓ fixedSubgroup automorphism) (inf_eq_left.mpr (le_sup_left : left ≤ product)))
  have hrightFixedMap : (localRight ⊓ fixedSubgroup productAutomorphism).map product.subtype =
      right ⊓ fixedSubgroup automorphism := by
    rw [Subgroup.map_inf _ _ _ product.subtype_injective, hrightMap, hfixedMap]
    exact (inf_assoc right product (fixedSubgroup automorphism)).symm.trans
      (congrArg (fun subgroup : Subgroup G =>
      subgroup ⊓ fixedSubgroup automorphism) (inf_eq_left.mpr (le_sup_right : right ≤ product)))
  have hmap := Subgroup.map_mono (f := product.subtype) hlocalDerived
  rwa [Subgroup.map_commutator, hfixedMap, Subgroup.map_sup,
    hleftFixedMap, hrightFixedMap] at hmap

end CFSG.ComponentClassification.FixedCommutingProduct

end

namespace CFSG.LocalAnalysis.UniquenessCase.UCK.SzFix
open CFSG.ComponentClassification.FixedCommutingProduct (fixedSubgroup)

public theorem card_fixed_eq_of_intertwine {G H : Type*} [Group G] [Group H] (v : G ≃* H)
    (α : MulAut G) (β : MulAut H) (hβ : ∀ x, β (v x) = v (α x)) :
    Nat.card (fixedSubgroup α) = Nat.card (fixedSubgroup β) := by
  refine Nat.card_congr (Equiv.subtypeEquiv v.toEquiv fun x => ?_)
  show α x = x ↔ β (v x) = v x
  rw [hβ, v.injective.eq_iff]

end CFSG.LocalAnalysis.UniquenessCase.UCK.SzFix

namespace CFSG.ComponentClassification.ExcSelector
open CFSG
open Subgroup
open CFSG.ComponentClassification.FixedCommutingProduct (fixedSubgroup)
variable {C : Type} {C' : Type} [Group C] [Group C']

public theorem _root_.CFSG.ComponentClassification.CatFC.fixedSubgroup_congr_eq (e : C ≃* C') (α : MulAut C) :
    fixedSubgroup (MulAut.congr e α) = (fixedSubgroup α).map e.toMonoidHom := by
  ext y
  obtain ⟨x, rfl⟩ := e.surjective y
  change e (α (e.symm (e x))) = e x ↔ e x ∈ (fixedSubgroup α).map e.toMonoidHom
  rw [MulEquiv.symm_apply_apply, Subgroup.mem_map]
  constructor
  · intro h
    exact ⟨x, e.injective h, rfl⟩
  · rintro ⟨x', hx', hxx'⟩
    have hx : x' = x := e.injective hxx'
    subst hx
    exact congrArg e hx'

end CFSG.ComponentClassification.ExcSelector

namespace CFSG.Sporadic.ONOddCore
open CFSG.ComponentClassification
open CFSG.ComponentClassification.FixedCommutingProduct (fixedSubgroup)

public theorem fixedSubgroup_one {G : Type*} [Group G] : fixedSubgroup (1 : MulAut G) = ⊤ := by
  ext x
  exact ⟨fun _ => trivial, fun _ => rfl⟩

end CFSG.Sporadic.ONOddCore

namespace CFSG.HardMathSupport.Lang.E6Descent
open CFSG
open CFSG.ComponentClassification.FixedCommutingProduct (fixedSubgroup)
set_option linter.unusedSectionVars false

public theorem _root_.CFSG.HardMathSupport.Lang.E6Descent.fixedSubgroup_inv_eq {X : Type*} [Group X] (α : MulAut X) :
    fixedSubgroup α⁻¹ = fixedSubgroup α := by
  ext x
  change α⁻¹ x = x ↔ α x = x
  rw [MulAut.inv_apply, MulEquiv.symm_apply_eq, eq_comm]

end CFSG.HardMathSupport.Lang.E6Descent

namespace CFSG.HardMathSupport.Malle.E27Lie
open CFSG.ComponentClassification.FixedCommutingProduct (fixedSubgroup)

public theorem exists_fixed_three_subgroup_of_dvd {K : Type} [Group K] [Finite K] (u : MulAut K)
    (h : 27 ∣ Nat.card (fixedSubgroup u)) :
    ∃ Q : Subgroup K, (∀ x ∈ Q, u x = x) ∧ IsPGroup 3 Q ∧ 27 ≤ Nat.card Q := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow 3 ↥(fixedSubgroup u)))
  refine ⟨(P : Subgroup ↥(fixedSubgroup u)).map (fixedSubgroup u).subtype, ?_, ?_, ?_⟩
  · rintro _ ⟨y, -, rfl⟩
    exact y.2
  · exact P.isPGroup.map _
  · rw [Subgroup.card_map_of_injective (fixedSubgroup u).subtype_injective,
      Sylow.card_eq_multiplicity P]
    have h3 : 3 ^ 3 ∣ Nat.card (fixedSubgroup u) := by simpa using h
    have hne : Nat.card (fixedSubgroup u) ≠ 0 := Nat.card_pos.ne'
    have : 3 ≤ (Nat.card (fixedSubgroup u)).factorization 3 :=
      (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three hne).1 h3
    calc 27 = 3 ^ 3 := by norm_num
      _ ≤ 3 ^ (Nat.card (fixedSubgroup u)).factorization 3 :=
        Nat.pow_le_pow_right (by norm_num) this

end CFSG.HardMathSupport.Malle.E27Lie

namespace CFSG.SeitzReduction.TwistedE6Pilot
open Subgroup
open CFSG.ComponentClassification.FixedCommutingProduct (fixedSubgroup)
variable {M : Type*} {E : Type*} [Group M] [Group E]

public theorem fixedSubgroup_mulAutCongr (ψ : M ≃* E) (β : MulAut M) :
    fixedSubgroup (MulAut.congr ψ β) = (fixedSubgroup β).map ψ.toMonoidHom := by
  ext x
  constructor
  · intro hx
    refine ⟨ψ.symm x, ?_, by simp⟩
    have hx' : ψ (β (ψ.symm x)) = x := hx
    change β (ψ.symm x) = ψ.symm x
    apply ψ.injective
    rw [MulEquiv.apply_symm_apply]
    exact hx'
  · rintro ⟨y, hy, rfl⟩
    have hy' : β y = y := hy
    change ψ (β (ψ.symm (ψ y))) = ψ y
    rw [MulEquiv.symm_apply_apply, hy']

end CFSG.SeitzReduction.TwistedE6Pilot

namespace CFSG.ComponentClassification.OddClassSelector
open Subgroup
open CFSG.ComponentClassification.FixedCommutingProduct (fixedSubgroup)

public theorem _root_.CFSG.ComponentClassification.CatalogueBOrthogonalFixedTransfer.fixedSubgroup_map_of_intertwining {P P' : Type*} [Group P] [Group P'] (e : P ≃* P')
    (α : MulAut P) (α' : MulAut P') (h : ∀ x, e (α x) = α' (e x)) :
    (fixedSubgroup α).map e.toMonoidHom = fixedSubgroup α' := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    change α' (e x) = e x
    rw [← h]
    exact congrArg e hx
  · intro hy
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    change α (e.symm y) = e.symm y
    apply e.injective
    rw [h, e.apply_symm_apply]
    exact hy

end CFSG.ComponentClassification.OddClassSelector

namespace CFSG.LocalAnalysis.ComponentInitial
open Subgroup
open CFSG.ComponentClassification.FixedCommutingProduct (fixedSubgroup)
open scoped commutatorElement
variable {G : Type*} [Group G]

public theorem _root_.CFSG.ComponentClassification.CatFC.nfdc_mem_fixedSubgroup {a : MulAut G} {x : G} : x ∈ fixedSubgroup a ↔ a x = x :=
  Iff.rfl

end CFSG.LocalAnalysis.ComponentInitial

namespace CFSG.LocalAnalysis.AGL81TheoremCD.Section14.CentralLift
open CFSG.ComponentClassification

public theorem _root_.CFSG.OddStandard.AltStdSec.lookup_fixedSubgroup_conj {L : Type} [Group L] (x : L) :
    FixedCommutingProduct.fixedSubgroup (MulAut.conj x) = Subgroup.centralizer ({x} : Set L) := by
  ext y
  rw [show y ∈ FixedCommutingProduct.fixedSubgroup (MulAut.conj x) ↔ MulAut.conj x y = y by
    simp [FixedCommutingProduct.fixedSubgroup]]
  rw [MulAut.conj_apply, Subgroup.mem_centralizer_singleton_iff, mul_inv_eq_iff_eq_mul]
  exact eq_comm

end CFSG.LocalAnalysis.AGL81TheoremCD.Section14.CentralLift

namespace CFSG.ComponentClassification.CatalogueBUnitaryB
variable {G : Type*} [Group G]

public theorem _root_.CFSG.ComponentClassification.AschbacherComponentInvolution.fixed_conjugation_eq_centralizer (a : G) :
    FixedCommutingProduct.fixedSubgroup (MulAut.conj a) = Subgroup.centralizer {a} := by
  ext x
  rw [Subgroup.mem_centralizer_singleton_iff]
  change a * x * a⁻¹ = x ↔ x * a = a * x
  rw [mul_inv_eq_iff_eq_mul]
  exact eq_comm

end CFSG.ComponentClassification.CatalogueBUnitaryB

namespace CFSG.ComponentClassification.CatFC.PSLA6
open Subgroup
open CFSG
open CFSG.ComponentClassification.FixedCommutingProduct (fixedSubgroup)

public theorem card_fixedSubgroup_dvd {X : Type} [Group X] [Finite X] (σ : MulAut X) :
    Nat.card (fixedSubgroup σ) ∣ Nat.card X :=
  Subgroup.card_subgroup_dvd_card (fixedSubgroup σ)

end CFSG.ComponentClassification.CatFC.PSLA6

namespace CFSG.HardMathSupport.Lang.E6Descent
open CFSG.ComponentClassification.FixedCommutingProduct (fixedSubgroup)
variable {G : Type*} [Group G]

public theorem _root_.CFSG.LocalAnalysis.RankFourTheoremC.PEmpty.KD291OL.fixedSubgroup_le_pow' (α : MulAut G) (n : ℕ) : fixedSubgroup α ≤ fixedSubgroup (α ^ n) := by
  intro x hx
  have hfix : α x = x := hx
  show (α ^ n) x = x
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, MulAut.mul_apply, hfix]
    exact ih

end CFSG.HardMathSupport.Lang.E6Descent

namespace CFSG.ComponentClassification.HarrisLit.T1.P51e
open CFSG
open Subgroup

public theorem _root_.CFSG.OddStandard.HigherRank.LinUnit.centralizer_singleton_eq_fixedSubgroup {X : Type} [Group X] (z : X) :
    centralizer ({z} : Set X) = FixedCommutingProduct.fixedSubgroup (MulAut.conj z) := by
  ext x
  rw [mem_centralizer_singleton_iff]
  change _ ↔ MulAut.conj z x = x
  rw [MulAut.conj_apply, mul_inv_eq_iff_eq_mul]
  exact eq_comm

end CFSG.ComponentClassification.HarrisLit.T1.P51e

namespace CFSG.Sporadic.ONOddCore
open CFSG.ComponentClassification
open CFSG.ComponentClassification.FixedCommutingProduct (fixedSubgroup)

public theorem fixedSubgroup_map_congr {G G' : Type*} [Group G] [Group G'] (φ : G ≃* G')
    (β : MulAut G) : (fixedSubgroup β).map φ.toMonoidHom = fixedSubgroup (MulAut.congr φ β) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx' : β x = x := hx
    show MulAut.congr φ β (φ x) = φ x
    simp [MulAut.congr_apply, hx']
  · intro hy
    have hy' : φ (β (φ.symm y)) = y := hy
    refine ⟨φ.symm y, ?_, by simp⟩
    show β (φ.symm y) = φ.symm y
    calc β (φ.symm y) = φ.symm (φ (β (φ.symm y))) := (φ.symm_apply_apply _).symm
      _ = φ.symm y := by rw [hy']

end CFSG.Sporadic.ONOddCore

namespace CFSG.ComponentClassification.CatFC
open Subgroup
open CFSG
open CFSG.ComponentClassification.FixedCommutingProduct (fixedSubgroup)
variable {S : Type} [Group S] [Finite S]

omit [Finite S] in
public theorem _root_.CFSG.ComponentClassification.CatFC.card_quotient_center_dvd_card_group {σ : MulAut S} (D : Subgroup ↥(fixedSubgroup σ)) :
    Nat.card (↥D ⧸ center ↥D) ∣ Nat.card S :=
  (Subgroup.card_quotient_dvd_card _).trans
    ((Subgroup.card_subgroup_dvd_card D).trans (Subgroup.card_subgroup_dvd_card _))

end CFSG.ComponentClassification.CatFC

namespace CFSG.SeitzReduction.SymplecticPilot
open Subgroup
open CFSG.ComponentClassification.FixedCommutingProduct (fixedSubgroup)

public theorem fixedSubgroup_conj_eq_map {X : Type*} [Group X] (c β : MulAut X) :
    fixedSubgroup (c * β * c⁻¹) = (fixedSubgroup β).map c.toMonoidHom := by
  ext x
  rw [mem_map_equiv]
  change (c * β * c⁻¹) x = x ↔ β (c.symm x) = c.symm x
  rw [MulAut.mul_apply, MulAut.mul_apply, MulAut.inv_apply]
  constructor
  · intro h
    have h1 := congrArg c.symm h
    rwa [MulEquiv.symm_apply_apply] at h1
  · intro h
    rw [h, MulEquiv.apply_symm_apply]

end CFSG.SeitzReduction.SymplecticPilot

namespace CFSG.HardMathSupport.Lang.Coordinator
open CFSG.ComponentClassification.FixedCommutingProduct (fixedSubgroup)

public theorem card_fixedSubgroup_congr {G H : Type*} [Group G] [Group H] (θ : G ≃* H) (α : MulAut G) :
    Nat.card (fixedSubgroup (MulAut.congr θ α)) = Nat.card (fixedSubgroup α) :=
  (LocalAnalysis.UniquenessCase.UCK.SzFix.card_fixed_eq_of_intertwine θ α _ fun x => by
    simp [MulAut.congr_apply]).symm

end CFSG.HardMathSupport.Lang.Coordinator

namespace CFSG.LargeExtraspecial.AS35W
open Subgroup

public theorem _root_.CFSG.ASVolI.burnsideF4ja_card_centralizer_of_isConj {G : Type} [Group G] {a b : G} (h : IsConj a b) :
    Nat.card (centralizer ({a} : Set G)) = Nat.card (centralizer ({b} : Set G)) := by
  obtain ⟨c, rfl⟩ := isConj_iff.1 h
  have := centralizer_map (MulAut.conj c) a
  simp only [MulAut.conj_apply] at this
  rw [this, Subgroup.card_map_of_injective (MulAut.conj c).injective]

end CFSG.LargeExtraspecial.AS35W

namespace CFSG.ComponentClassification.SolMax.FiveCat
open CFSG
open Subgroup
open CFSG.ComponentClassification.FixedCommutingProduct (fixedSubgroup)

public theorem fixedSubgroup_conj_eq {H : Type} [Group H] (M : Subgroup H) {x : H}
    (hxN : x ∈ normalizer (M : Set H)) :
    fixedSubgroup (M.normalizerMonoidHom ⟨x, hxN⟩) =
      (M ⊓ centralizer ({x} : Set H)).subgroupOf M := by
  ext a
  rw [CatFC.nfdc_mem_fixedSubgroup, mem_subgroupOf, mem_inf,
    mem_centralizer_singleton_iff]
  constructor
  · intro ha
    have h1 := congrArg Subtype.val ha
    change x * (a : H) * x⁻¹ = (a : H) at h1
    refine ⟨a.2, ?_⟩
    calc (a : H) * x = x * a * x⁻¹ * x := by rw [h1]
      _ = x * a := by group
  · rintro ⟨-, ha⟩
    apply Subtype.ext
    change x * (a : H) * x⁻¹ = (a : H)
    calc x * (a : H) * x⁻¹ = a * x * x⁻¹ := by rw [ha]
      _ = a := by group

end CFSG.ComponentClassification.SolMax.FiveCat
