module

public import Mathlib
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import CFSG.LocalAnalysis.ComponentClassification.PerfectAutomorphisms
public import CFSG.LocalAnalysis.ComponentClassification.SolvableKernelContainment
public import CFSG.LocalAnalysis.ComponentClassification.InvolutionDiagonal
public import CFSG.LocalAnalysis.ComponentClassification.PerfectCentralQuotient
public import CFSG.LocalAnalysis.ComponentClassification.FixedNormalCentralizer
import CFSG.Shared.Mathlib.GroupTheory.IsPerfect

public section

namespace CFSG.ComponentClassification.OuterAutomorphisms

@[expose] noncomputable def inner (G : Type*) [Group G] : Subgroup (MulAut G) :=
  (MulAut.conj : G →* MulAut G).range

theorem inner_normal (G : Type*) [Group G] : (inner G).Normal := by
  constructor
  intro automorphism hautomorphism conjugator
  obtain ⟨element, rfl⟩ := hautomorphism
  refine ⟨conjugator element, ?_⟩
  apply MulEquiv.ext
  intro member
  change conjugator element * member * (conjugator element)⁻¹ =
    conjugator (element * conjugator.symm member * element⁻¹)
  rw [map_mul, map_mul, map_inv, conjugator.apply_symm_apply]

noncomputable instance innerNormal (G : Type*) [Group G] : (inner G).Normal :=
  inner_normal G

noncomputable abbrev Outer (G : Type*) [Group G] := MulAut G ⧸ inner G

theorem inner_map_congr {G H : Type*} [Group G] [Group H] (equivalence : G ≃* H) :
    (inner G).map (MulAut.congr equivalence).toMonoidHom = inner H := by
  ext automorphism
  constructor
  · rintro ⟨lift, ⟨element, rfl⟩, rfl⟩
    exact ⟨equivalence element, (congr_conj equivalence element).symm⟩
  · rintro ⟨element, rfl⟩
    refine ⟨MulAut.conj (equivalence.symm element), ⟨equivalence.symm element, rfl⟩, ?_⟩
    exact (congr_conj equivalence (equivalence.symm element)).trans
      (congrArg MulAut.conj (equivalence.apply_symm_apply element))

@[expose] noncomputable def equivalence {G H : Type*} [Group G] [Group H] (groupEquivalence : G ≃* H) :
    Outer G ≃* Outer H :=
  QuotientGroup.congr (inner G) (inner H) (MulAut.congr groupEquivalence)
    (inner_map_congr groupEquivalence)

theorem solvable_of_equiv {G H : Type*} [Group G] [Group H] (groupEquivalence : G ≃* H)
    [Group.IsSolvable (Outer G)] : Group.IsSolvable (Outer H) :=
  Group.isSolvable_of_surjective (equivalence groupEquivalence).surjective

theorem solvable_centerQuotient_of_equiv {G H : Type*} [Group G] [Group H]
    (groupEquivalence : G ≃* H) [Group.IsSolvable (Outer (G ⧸ Subgroup.center G))] :
    Group.IsSolvable (Outer (H ⧸ Subgroup.center H)) :=
  solvable_of_equiv (QuotientGroup.congr (Subgroup.center G) (Subgroup.center H)
    groupEquivalence (center_map_equiv groupEquivalence))

theorem centerQuotient_inner_le {G : Type*} [Group G] :
    inner G ≤ (inner (G ⧸ Subgroup.center G)).comap
      (PerfectAutomorphisms.centerQuotientHom G) := by
  intro automorphism hautomorphism
  obtain ⟨element, rfl⟩ := hautomorphism
  exact ⟨(QuotientGroup.mk' (Subgroup.center G)) element, (PerfectAutomorphisms.centerQuotientHom_conj element).symm⟩

@[expose] noncomputable def centerQuotientOuterHom (G : Type*) [Group G] :
    Outer G →* Outer (G ⧸ Subgroup.center G) :=
  QuotientGroup.map (inner G) (inner (G ⧸ Subgroup.center G))
    (PerfectAutomorphisms.centerQuotientHom G) centerQuotient_inner_le

theorem centerQuotient_outer_injective (G : Type*) [Group G] [Group.IsPerfect G] :
    Function.Injective (centerQuotientOuterHom G) := by
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply le_antisymm _ bot_le
  intro member hmember
  obtain ⟨automorphism, rfl⟩ := QuotientGroup.mk'_surjective (inner G) member
  have hinner : PerfectAutomorphisms.centerQuotientHom G automorphism ∈
      inner (G ⧸ Subgroup.center G) := by
    apply (QuotientGroup.eq_one_iff _).mp
    exact hmember
  obtain ⟨quotientElement, hquotientElement⟩ := hinner
  obtain ⟨element, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center G) quotientElement
  have heq : MulAut.conj element = automorphism :=
    PerfectAutomorphisms.centerQuotientHom_injective G
      ((PerfectAutomorphisms.centerQuotientHom_conj element).trans hquotientElement)
  apply Subgroup.mem_bot.mpr
  apply (QuotientGroup.eq_one_iff _).mpr
  exact ⟨element, heq⟩

theorem solvable_of_centerQuotient (G : Type*) [Group G] [Group.IsPerfect G]
    [Group.IsSolvable (Outer (G ⧸ Subgroup.center G))] : Group.IsSolvable (Outer G) :=
  Group.isSolvable_of_isSolvable_injective (centerQuotient_outer_injective G)

theorem perfect_action_inner {A G : Type*} [Group A] [Group.IsPerfect A] [Group G]
    [Group.IsSolvable (Outer G)] (action : A →* MulAut G) (actor : A) :
    ∃ element : G, action actor = MulAut.conj element := by
  have htrivial := hom_eq_one
    ((QuotientGroup.mk' (inner G)).comp action)
  have hone := congrArg (fun homomorphism : A →* Outer G => homomorphism actor) htrivial
  have hinner : action actor ∈ inner G := (QuotientGroup.eq_one_iff _).mp hone
  obtain ⟨element, heq⟩ := hinner
  exact ⟨element, heq.symm⟩

end CFSG.ComponentClassification.OuterAutomorphisms

end

namespace CFSG.Quasithin.H13.NQCore
open CFSG.ComponentClassification.OuterAutomorphisms (Outer inner equivalence)
open scoped commutatorElement

public theorem _root_.CFSG.GH72.outer_mul_comm_of_mulEquiv {X Y : Type*} [Group X] [Group Y] (e : X ≃* Y)
    (h : ∀ a b : Outer Y, a * b = b * a) : ∀ a b : Outer X, a * b = b * a := fun a b =>
  (equivalence e).injective (by rw [map_mul, map_mul]; exact h _ _)

end CFSG.Quasithin.H13.NQCore

namespace CFSG.ComponentClassification.RestrictedStd.Spor
open CFSG
open Subgroup
open CFSG.ComponentClassification.OuterAutomorphisms

public theorem mem_inner_of_odd_card_outer {G : Type*} [Group G]
    (hodd : Odd (Nat.card (Outer G))) {α : MulAut G} (h2 : α * α = 1) : α ∈ inner G := by
  have hdvd : orderOf (α : Outer G) ∣ 2 := by
    apply orderOf_dvd_of_pow_eq_one
    rw [sq, ← QuotientGroup.mk_mul, h2, QuotientGroup.mk_one]
  have hodd' : ¬ 2 ∣ Nat.card (Outer G) := by
    rw [← even_iff_two_dvd]
    exact Nat.not_even_iff_odd.2 hodd
  have h1 : orderOf (α : Outer G) = 1 := by
    rcases (Nat.dvd_prime Nat.prime_two).1 hdvd with h | h
    · exact h
    · exact absurd (h ▸ orderOf_dvd_natCard (α : Outer G)) hodd'
  rw [orderOf_eq_one_iff, QuotientGroup.eq_one_iff] at h1
  exact h1

end CFSG.ComponentClassification.RestrictedStd.Spor

namespace CFSG.LocalAnalysis.RankThreeUC.S15

public theorem kout_of_isPGroup {S : Type} [Group S]
    (h : IsPGroup 2 (CFSG.ComponentClassification.OuterAutomorphisms.Outer S)) (φ : MulAut S) :
    ∃ k : ℕ, φ ^ (2 ^ k) ∈ (MulAut.conj : S →* MulAut S).range := by
  obtain ⟨k, hk⟩ := h (QuotientGroup.mk φ)
  refine ⟨k, ?_⟩
  have h1 : (QuotientGroup.mk (φ ^ 2 ^ k) :
      CFSG.ComponentClassification.OuterAutomorphisms.Outer S) = 1 := by
    rw [QuotientGroup.mk_pow]
    exact hk
  exact (QuotientGroup.eq_one_iff (N := CFSG.ComponentClassification.OuterAutomorphisms.inner S) _).1 h1

end CFSG.LocalAnalysis.RankThreeUC.S15

namespace CFSG.RankThree.PartTwo.KFacts
open CFSG
open CFSG.ComponentClassification.OuterAutomorphisms (Outer inner)
variable {M : Type*} {N : Type*} [Group M] [Group N]

public theorem isCyclic_outer_of_normalForm {Γ : Type*} [Group Γ] [IsCyclic Γ] (ψ : Γ →* MulAut M)
    (h : ∀ α : MulAut M, ∃ (m : M) (γ : Γ), α = MulAut.conj m * ψ γ) :
    IsCyclic (Outer M) := by
  refine isCyclic_of_surjective ((QuotientGroup.mk' (inner M)).comp ψ) fun x => ?_
  induction x using QuotientGroup.induction_on with
  | H α =>
    obtain ⟨m, γ, rfl⟩ := h α
    refine ⟨γ, ?_⟩
    rw [MonoidHom.comp_apply, QuotientGroup.mk'_apply, QuotientGroup.mk_mul,
      (QuotientGroup.eq_one_iff (N := inner M) _).mpr ⟨m, rfl⟩, one_mul]

end CFSG.RankThree.PartTwo.KFacts

namespace CFSG.RankThree.PartTwo.Sec14.Ronan148K
open CFSG
open CFSG.ComponentClassification.OuterAutomorphisms (Outer)

public theorem card_mulAut_dvd_of_outer_dvd {X : Type} [Group X] [Finite X] {k : ℕ}
    (hk : Nat.card (Outer X) ∣ k) : Nat.card (MulAut X) ∣ k * Nat.card X := by
  have : Finite (MulAut X) :=
    Finite.of_injective (fun φ : MulAut X => (φ : X → X)) DFunLike.coe_injective
  have hinner :
      Nat.card (CFSG.ComponentClassification.OuterAutomorphisms.inner X) ∣ Nat.card X := by
    have h1 : Nat.card (CFSG.ComponentClassification.OuterAutomorphisms.inner X) =
        Nat.card (X ⧸ (MulAut.conj : X →* MulAut X).ker) :=
      (Nat.card_congr
        (QuotientGroup.quotientKerEquivRange (MulAut.conj : X →* MulAut X)).toEquiv).symm
    rw [h1]
    exact Subgroup.card_quotient_dvd_card _
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup
    (CFSG.ComponentClassification.OuterAutomorphisms.inner X)]
  exact mul_dvd_mul hk hinner

end CFSG.RankThree.PartTwo.Sec14.Ronan148K

namespace CFSG.EvenSmallLie.CatalogOrders
open CFSG.ComponentClassification.OuterAutomorphisms (Outer)

public theorem _root_.CFSG.Quasithin.Insp7.card_mulAut_dvd_mul_outer (T : Type) [Group T] [Finite T] :
    Nat.card (MulAut T) ∣ Nat.card T * Nat.card (Outer T) := by
  have h := (ComponentClassification.OuterAutomorphisms.inner T).card_mul_index
  rw [Subgroup.index_eq_card] at h
  rw [← h]
  exact Nat.mul_dvd_mul_right (Subgroup.card_range_dvd _) _

end CFSG.EvenSmallLie.CatalogOrders

namespace CFSG.RankThree.PartTwo.Sec4.Item49Small
open CFSG
open CFSG.ComponentClassification.OuterAutomorphisms (Outer equivalence)

public theorem _root_.CFSG.RankThree.PartTwo.Sec4.Item49OddChar.not_three_dvd_card_outer_of_mulEquiv {X Y : Type*} [Group X] [Group Y] (e : X ≃* Y)
    (h : ¬ 3 ∣ Nat.card (Outer Y)) : ¬ 3 ∣ Nat.card (Outer X) := by
  rwa [Nat.card_congr (equivalence e).toEquiv]

end CFSG.RankThree.PartTwo.Sec4.Item49Small

namespace CFSG.Quasithin.A10
open CFSG.ComponentClassification.OuterAutomorphisms

public theorem _root_.CFSG.ClassicalInvolution.Q3.TL4.Bend.finite_outer' {X : Type*} [Group X] [Finite X] : Finite (Outer X) := by
  have : Finite (MulAut X) :=
    Finite.of_injective (fun σ : MulAut X => (σ : X → X)) (fun σ τ hστ => MulEquiv.ext
      (fun x => congrFun hστ x))
  exact Quotient.finite _

end CFSG.Quasithin.A10

namespace CFSG.LocalAnalysis.GLTheoremA.HDesc
open CFSG.ComponentClassification.OuterAutomorphisms (inner Outer)
open scoped MatrixGroups commutatorElement

public theorem _root_.CFSG.HardMathSupport.Dickson.Sec6.I1431.t6outreef4_commutator_le_inner {S : Type} [Group S] (h : IsCyclic (Outer S)) :
    commutator (MulAut S) ≤ inner S := by
  rw [commutator_def, Subgroup.commutator_le]
  intro g _ g' _
  have hcomm : Commute (QuotientGroup.mk g : Outer S) (QuotientGroup.mk g') :=
    (IsCyclic.commGroup (α := Outer S)).mul_comm _ _
  have : (QuotientGroup.mk ⁅g, g'⁆ : Outer S) = 1 := by
    rw [commutatorElement_def, QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
      QuotientGroup.mk_inv]
    exact (commutatorElement_eq_one_iff_mul_comm.2 hcomm.eq)
  exact (QuotientGroup.eq_one_iff _).1 this

end CFSG.LocalAnalysis.GLTheoremA.HDesc

namespace CFSG.LargeExtraspecial.DW
open CFSG.ComponentClassification.OuterAutomorphisms

public theorem isPGroup_outer_of_mulEquiv {X Y : Type*} [Group X] [Group Y] (e : X ≃* Y)
    (h : IsPGroup 2 (Outer Y)) : IsPGroup 2 (Outer X) :=
  h.of_equiv (equivalence e).symm

end CFSG.LargeExtraspecial.DW

namespace CFSG.ClassicalInvolution.Q3.PhilipHall.Frame.TwinPerp23.GOC
open CFSG.ComponentClassification.OuterAutomorphisms (Outer inner)

public theorem _root_.CFSG.LocalAnalysis.UniquenessCase.UC22.uc22p22g_finite_outer (L : Type) [Group L] [Finite L] : Finite (Outer L) := by
  have : Finite (MulAut L) :=
    Finite.of_injective (fun f : MulAut L => (f : L → L)) DFunLike.coe_injective
  infer_instance

end CFSG.ClassicalInvolution.Q3.PhilipHall.Frame.TwinPerp23.GOC

namespace CFSG.LocalAnalysis.RankThreeTheoremC.SevenFourTwo
open CFSG.ComponentClassification.OuterAutomorphisms (Outer inner)

public theorem _root_.CFSG.QuasithinUnique.Id2519.centralizer_inner_eq_bot_of_center_bot {S : Type*} [Group S] (hZ : Subgroup.center S = ⊥) :
    Subgroup.centralizer ((inner S : Subgroup (MulAut S)) : Set (MulAut S)) = ⊥ := by
  refine eq_bot_iff.mpr fun α hα => ?_
  rw [Subgroup.mem_bot]
  have key : ∀ g z : S, g * z * g⁻¹ = α g * z * (α g)⁻¹ := by
    intro g z
    have h := congrArg (fun f : MulAut S => f (α.symm z))
      (Subgroup.mem_centralizer_iff.mp hα (MulAut.conj g) ⟨g, rfl⟩)
    simpa only [MulAut.mul_apply, MulAut.conj_apply, map_mul, map_inv,
      MulEquiv.apply_symm_apply] using h
  ext x
  have hc : (α x)⁻¹ * x ∈ Subgroup.center S := by
    rw [Subgroup.mem_center_iff]
    intro z
    calc z * ((α x)⁻¹ * x) = (α x)⁻¹ * (α x * z * (α x)⁻¹) * x := by group
      _ = (α x)⁻¹ * (x * z * x⁻¹) * x := by rw [← key x z]
      _ = (α x)⁻¹ * x * z := by group
  rw [hZ, Subgroup.mem_bot, inv_mul_eq_one] at hc
  rw [MulAut.one_apply]
  exact hc

end CFSG.LocalAnalysis.RankThreeTheoremC.SevenFourTwo

namespace CFSG.GH74.GLS.Stage2.Signalizer.Ivk8
open Subgroup
open CFSG
open CFSG.ComponentClassification

public theorem _root_.CFSG.EvenSporadicStandard.HSStd.Zassenhaus.ONan.card_mulAut_le_of_card_outer_le {G : Type*} [Group G] [Finite G] {k : ℕ}
    (h : Nat.card (OuterAutomorphisms.Outer G) ≤ k) :
    Nat.card (MulAut G) ≤ k * Nat.card G := by
  have h1 := (OuterAutomorphisms.inner G).card_eq_card_quotient_mul_card_subgroup
  have h2 : Nat.card (OuterAutomorphisms.inner G) ≤ Nat.card G := by
    have hsurj : Function.Surjective
        (MonoidHom.rangeRestrict (MulAut.conj : G →* MulAut G)) :=
      MonoidHom.rangeRestrict_surjective _
    exact Nat.card_le_card_of_surjective _ hsurj
  rw [h1]
  exact Nat.mul_le_mul h h2

end CFSG.GH74.GLS.Stage2.Signalizer.Ivk8

namespace CFSG.SignalizerFunctorTheorem.McBride.UnitaryOut
open CFSG.ComponentClassification.OuterAutomorphisms (Outer inner)
variable {Y : Type*} [Group Y]

public theorem perfect_le_inner_of_outer_solvable [Group.IsSolvable (Outer Y)]
    (P : Subgroup (MulAut Y)) (hP : Group.IsPerfect P) :
    P ≤ (MulAut.conj : Y →* MulAut Y).range := by
  intro g hg
  have : Group.IsPerfect P := hP
  obtain ⟨x, hx⟩ := CFSG.ComponentClassification.OuterAutomorphisms.perfect_action_inner
    (A := P) (G := Y) P.subtype ⟨g, hg⟩
  exact ⟨x, hx.symm⟩

end CFSG.SignalizerFunctorTheorem.McBride.UnitaryOut

namespace CFSG.LocalAnalysis.ComponentInitial.SteinbergBM
open Subgroup
open CFSG.ComponentClassification.OuterAutomorphisms (inner)
variable {Y : Type} [Group Y] {D : Subgroup Y} [D.Normal]

public theorem conjNormal_mem_inner {a : Y} (ha : a ∈ D) : MulAut.conjNormal a ∈ inner D :=
  ⟨⟨a, ha⟩, MulEquiv.ext fun d => Subtype.ext (by
    change (⟨a, ha⟩ : D) * d * (⟨a, ha⟩ : D)⁻¹ = (MulAut.conjNormal a d : Y)
    rw [MulAut.conjNormal_apply]
    rfl)⟩

end CFSG.LocalAnalysis.ComponentInitial.SteinbergBM

namespace CFSG.SeitzReduction.UnitaryPilot
open Subgroup
open CFSG.ComponentClassification.OuterAutomorphisms
open CFSG.ComponentClassification

public theorem isCyclic_map_outer_of_mulEquiv {X Y : Type*} [Group X] [Group Y] (e : X ≃* Y)
    (hY : ∀ B : Subgroup (MulAut Y), IsPGroup 2 B → IsCyclic (B.map (QuotientGroup.mk' (inner Y))))
    (B : Subgroup (MulAut X)) (hB : IsPGroup 2 B) :
    IsCyclic (B.map (QuotientGroup.mk' (inner X))) := by
  set I := B.map (QuotientGroup.mk' (inner X)) with hI
  set J := (B.map (MulAut.congr e).toMonoidHom).map (QuotientGroup.mk' (inner Y)) with hJ
  have e1 : I.map (equivalence e).toMonoidHom = J := by
    rw [hI, hJ, map_map, map_map]
    rfl
  have hcyc : IsCyclic J := hY _ (hB.map (MulAut.congr e).toMonoidHom)
  have hcyc' : IsCyclic (I.map (equivalence e).toMonoidHom) := by rw [e1]; exact hcyc
  exact @isCyclic_of_injective _ _ _ _ hcyc'
    (I.equivMapOfInjective (equivalence e).toMonoidHom (equivalence e).injective).toMonoidHom
    (MulEquiv.injective _)

end CFSG.SeitzReduction.UnitaryPilot

namespace CFSG.Sporadic.Co1Schreier
open CFSG.ComponentClassification.OuterAutomorphisms

public theorem _root_.CFSG.RankThree.PartOne.card_outer_eq_of_mulEquiv {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    Nat.card (Outer G) = Nat.card (Outer H) :=
  Nat.card_congr (equivalence e).toEquiv

end CFSG.Sporadic.Co1Schreier

namespace CFSG.OddStandard.HigherRank.YamadaG23

public theorem y6f4a_perfect_le_of_outer {X : Type*} [Group X] {K : Subgroup X} [K.Normal]
    (hC : Subgroup.centralizer (K : Set X) = ⊥)
    (hout : Group.IsSolvable
      (CFSG.ComponentClassification.OuterAutomorphisms.Outer ↥K))
    {B : Subgroup X} (hB : ⁅B, B⁆ = B) : B ≤ K := by
  let τ : X →* CFSG.ComponentClassification.OuterAutomorphisms.Outer ↥K :=
    (QuotientGroup.mk'
      (CFSG.ComponentClassification.OuterAutomorphisms.inner ↥K)).comp MulAut.conjNormal
  have hker : ∀ x, τ x = 1 → x ∈ K := by
    intro x hx
    have hx' : (MulAut.conjNormal x : MulAut ↥K) ∈
        CFSG.ComponentClassification.OuterAutomorphisms.inner ↥K :=
      (QuotientGroup.eq_one_iff _).mp hx
    obtain ⟨k, hk⟩ := hx'
    have hcomm : ∀ y : X, y ∈ K → x * y * x⁻¹ = k * y * (k : X)⁻¹ := by
      intro y hy
      have h1 := congrArg (fun φ : MulAut ↥K => ((φ ⟨y, hy⟩ : ↥K) : X)) hk
      simpa [MulAut.conjNormal_apply] using h1.symm
    have hz : (k : X)⁻¹ * x ∈ Subgroup.centralizer (K : Set X) := by
      rw [Subgroup.mem_centralizer_iff]
      intro y hy
      have h1 := hcomm y hy
      calc y * ((k : X)⁻¹ * x) = (k : X)⁻¹ * (k * y * (k : X)⁻¹) * x := by group
        _ = (k : X)⁻¹ * (x * y * x⁻¹) * x := by rw [h1]
        _ = (k : X)⁻¹ * x * y := by group
    rw [hC, Subgroup.mem_bot] at hz
    have hx1 : x = k := by
      have h2 := congrArg (fun z => (k : X) * z) hz
      simpa using h2
    exact hx1 ▸ k.2
  have := hout
  have hperf : ⁅B.map τ, B.map τ⁆ = B.map τ := by
    rw [← Subgroup.map_commutator, hB]
  have hbot : B.map τ = ⊥ := by
    by_contra hne
    exact (ne_of_lt (Group.IsSolvable.commutator_lt_of_ne_bot hne)) hperf
  intro y hy
  refine hker y ?_
  have hmem : τ y ∈ B.map τ := ⟨y, hy, rfl⟩
  rw [hbot] at hmem
  simpa using hmem

end CFSG.OddStandard.HigherRank.YamadaG23

namespace CFSG.Quasithin.H13
open CFSG.ComponentClassification.OuterAutomorphisms (Outer inner)

public theorem _root_.CFSG.StandardType.ggCard_outer_congr {X Y : Type} [Group X] [Group Y] (e : X ≃* Y) :
    Nat.card (Outer X) = Nat.card (Outer Y) := by
  have hmap : (inner X).map (MulAut.congr e).toMonoidHom = inner Y := by
    apply le_antisymm
    · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨e x, (CFSG.ComponentClassification.OuterAutomorphisms.congr_conj e x).symm⟩
    · rintro _ ⟨y, rfl⟩
      refine ⟨MulAut.conj (e.symm y), ⟨e.symm y, rfl⟩, ?_⟩
      simp only [MulEquiv.coe_toMonoidHom]
      rw [CFSG.ComponentClassification.OuterAutomorphisms.congr_conj, e.apply_symm_apply]
  exact Nat.card_congr (QuotientGroup.congr (inner X) (inner Y) (MulAut.congr e) hmap).toEquiv

end CFSG.Quasithin.H13

namespace CFSG.GH74.GLS.IVK.Proofs2
open Subgroup
open CFSG
open CFSG.ComponentClassification
open CFSG.ComponentClassification.OuterAutomorphisms (Outer inner)
open scoped MatrixGroups commutatorElement

public theorem ivk93w_odd_commutator_outer_of_equiv {A B : Type} [Group A] [Group B] (e : A ≃* B)
    (h : Odd (Nat.card (commutator (Outer B)))) : Odd (Nat.card (commutator (Outer A))) := by
  refine h.of_dvd_nat ?_
  have hinj : Function.Injective (OuterAutomorphisms.equivalence e).toMonoidHom :=
    (OuterAutomorphisms.equivalence e).injective
  have h1 : (commutator (Outer A)).map (OuterAutomorphisms.equivalence e).toMonoidHom ≤
      commutator (Outer B) := by
    rw [_root_.commutator_def, _root_.commutator_def, Subgroup.map_commutator]
    exact Subgroup.commutator_mono le_top le_top
  rw [← Subgroup.card_map_of_injective hinj (K := commutator (Outer A))]
  exact Subgroup.card_dvd_of_le h1

end CFSG.GH74.GLS.IVK.Proofs2

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo

public theorem s16k_card_mulAut_dvd {S : Type} [Group S] [Finite S]
    (hout : Nat.card (CFSG.ComponentClassification.OuterAutomorphisms.Outer S) ∣ 2 ^ 3) :
    Nat.card (MulAut S) ∣ Nat.card S * 2 ^ 3 := by
  have hinner : Nat.card (CFSG.ComponentClassification.OuterAutomorphisms.inner S) ∣
      Nat.card S := by
    unfold CFSG.ComponentClassification.OuterAutomorphisms.inner
    exact Subgroup.card_range_dvd _
  rw [← Subgroup.card_mul_index
    (CFSG.ComponentClassification.OuterAutomorphisms.inner S), Subgroup.index_eq_card]
  exact mul_dvd_mul hinner hout

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.AGLEmbedding.ReeModel
open CFSG.ComponentClassification.OuterAutomorphisms (Outer inner)

public theorem isSolvable_of_stabilizer {Γ : Type*} [Group Γ] (U : Subgroup Γ)
    (hB : Group.IsSolvable ↥(Subgroup.normalizer (U : Set Γ)))
    (hO : Group.IsSolvable (Outer Γ)) (A : Subgroup (MulAut Γ))
    (hA : ∀ α ∈ A, U.map α.toMonoidHom = U) : Group.IsSolvable A := by
  set S₀ : Subgroup Γ := A.comap (MulAut.conj : Γ →* MulAut Γ) with hS₀
  have hle : S₀ ≤ Subgroup.normalizer (U : Set Γ) := by
    intro x hx
    have h1 := hA _ hx
    rw [Subgroup.mem_normalizer_iff]
    intro y
    have h2 : (MulAut.conj x) y ∈ U ↔ y ∈ U := by
      conv_lhs => rw [← h1]
      rw [Subgroup.mem_map_equiv, MulEquiv.symm_apply_apply]
    rw [← h2]
    simp [MulAut.conj_apply]
  have : Group.IsSolvable S₀ :=
    Group.isSolvable_of_isSolvable_injective (Subgroup.inclusion_injective hle)
  let f : S₀ →* A := ((MulAut.conj : Γ →* MulAut Γ).comp S₀.subtype).codRestrict A fun x => x.2
  let g : A →* Outer Γ := (QuotientGroup.mk' (inner Γ)).comp A.subtype
  refine Group.isSolvable_of_ker_le_range f g ?_
  intro α hα
  rw [MonoidHom.mem_ker, MonoidHom.comp_apply, Subgroup.coe_subtype, QuotientGroup.mk'_apply,
    QuotientGroup.eq_one_iff] at hα
  obtain ⟨x, hx⟩ := hα
  refine ⟨⟨x, ?_⟩, Subtype.ext hx⟩
  show (MulAut.conj : Γ →* MulAut Γ) x ∈ A
  rw [hx]
  exact α.2

end CFSG.AGLEmbedding.ReeModel

namespace CFSG.AGLEmbedding
open CFSG.ComponentClassification.OuterAutomorphisms

public theorem not_dvd_card_outer_of_mulEquiv {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    (h : Nat.card (Outer G) ∣ 2) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ¬ p ∣ Nat.card (Outer H) := by
  rw [← Nat.card_congr (CFSG.ComponentClassification.OuterAutomorphisms.equivalence e).toEquiv]
  exact fun hd => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hd.trans h))

end CFSG.AGLEmbedding

namespace CFSG.AGLEmbedding
open CFSG.ComponentClassification.OuterAutomorphisms

public theorem card_outer_dvd_two_of_eq {G : Type*} [Group G]
    (h : Nat.card (Outer G) = 1 ∨ Nat.card (Outer G) = 2) : Nat.card (Outer G) ∣ 2 := by
  rcases h with h | h <;> rw [h]
  exact one_dvd 2

end CFSG.AGLEmbedding

namespace CFSG.ProperTwoGeneratedCore.HighRankPair
open CFSG.ComponentClassification.OuterAutomorphisms (Outer inner)

public theorem le_inner_of_isPGroup_two {H : Type*} [Group H] (hodd : Odd (Nat.card (Outer H)))
    (P : Subgroup (MulAut H)) (hP : IsPGroup 2 P) : P ≤ inner H := by
  intro x hx
  obtain ⟨k, hk⟩ := hP ⟨x, hx⟩
  have hk' : x ^ 2 ^ k = 1 := by
    simpa using congrArg Subtype.val hk
  have h1 : orderOf (x : Outer H) ∣ 2 ^ k :=
    orderOf_dvd_of_pow_eq_one (by rw [← QuotientGroup.mk_pow, hk', QuotientGroup.mk_one])
  have hcop : Nat.Coprime (2 ^ k) (Nat.card (Outer H)) :=
    Nat.Coprime.pow_left k (Nat.coprime_two_left.2 hodd)
  have h3 : orderOf (x : Outer H) = 1 :=
    Nat.eq_one_of_dvd_coprimes hcop h1 (orderOf_dvd_natCard _)
  rw [orderOf_eq_one_iff] at h3
  exact (QuotientGroup.eq_one_iff x).1 h3

end CFSG.ProperTwoGeneratedCore.HighRankPair

namespace CFSG.AGLEmbedding

open CFSG.ComponentClassification.OuterAutomorphisms in
public theorem isSolvable_outer_congr {A B : Type*} [Group A] [Group B] (e : A ≃* B)
    (h : Group.IsSolvable (Outer B)) : Group.IsSolvable (Outer A) := by
  have hmap : (inner A).map (MulAut.congr e : MulAut A ≃* MulAut B).toMonoidHom = inner B := by
    ext β
    constructor
    · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
      refine ⟨e a, ?_⟩
      ext b
      simp [MulAut.congr, MulAut.conj_apply]
    · rintro ⟨b, rfl⟩
      refine ⟨MulAut.conj (e.symm b), ⟨e.symm b, rfl⟩, ?_⟩
      ext x
      simp [MulAut.congr, MulAut.conj_apply]
  have : (inner A).Normal := inner_normal A
  have : (inner B).Normal := inner_normal B
  let f : Outer A ≃* Outer B := QuotientGroup.congr (inner A) (inner B) (MulAut.congr e) hmap
  exact Group.isSolvable_of_isSolvable_injective (f := f.toMonoidHom) f.injective

end CFSG.AGLEmbedding

namespace CFSG.Quasithin.H13.NQCat.T513P
open CFSG.ComponentClassification.OuterAutomorphisms

public theorem mem_inner_of_equiv {X Y : Type} [Group X] [Group Y] (e : X ≃* Y)
    (h : ∀ ψ : MulAut Y, ψ ∈ inner Y) (φ : MulAut X) : φ ∈ inner X := by
  have h1 := h (MulAut.congr e φ)
  rw [← inner_map_congr e] at h1
  obtain ⟨ψ, hψ, hψe⟩ := h1
  have : ψ = φ := (MulAut.congr e).injective hψe
  rwa [← this]

end CFSG.Quasithin.H13.NQCat.T513P

namespace CFSG.RankThree.PartOne.CTP
open CFSG.ComponentClassification.OuterAutomorphisms (Outer inner equivalence)

public theorem card_outer_eq_of_hom {X C : Type*} [Group X] [Group C] (Θ : MulAut X →* C)
    (hsurj : Function.Surjective Θ) (hker : Θ.ker = inner X) :
    Nat.card (Outer X) = Nat.card C :=
  Nat.card_congr ((QuotientGroup.quotientMulEquivOfEq hker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective Θ hsurj)).toEquiv

end CFSG.RankThree.PartOne.CTP

namespace CFSG.RankThree.PartTwo.Sec13.KF135Proof.FamOdd
open CFSG
open Subgroup
open CFSG.ComponentClassification.OuterAutomorphisms (inner Outer)

public theorem card_outer_dvd_two_of_le {S : Type} [Group S] [Finite S]
    (h : Nat.card (Outer S) ≤ 2) : Nat.card (Outer S) ∣ 2 := by
  have h0 : 0 < Nat.card (Outer S) := Nat.card_pos
  interval_cases (Nat.card (Outer S)) <;> norm_num

end CFSG.RankThree.PartTwo.Sec13.KF135Proof.FamOdd

namespace CFSG.Quasithin.S152W
open CFSG.ComponentClassification.OuterAutomorphisms

public theorem _root_.CFSG.ComponentClassification.InnerActionOrder.centerless_card (M : Type*) [Group M] (hc : Subgroup.center M = ⊥) :
    Nat.card (inner M) = Nat.card M := by
  have hinj : Function.Injective (MulAut.conj : M →* MulAut M) := by
    rw [injective_iff_map_eq_one]
    intro x hx
    have hcentral : x ∈ Subgroup.center M := by
      refine Subgroup.mem_center_iff.mpr fun y => ?_
      have hconj := congrArg (fun f : MulAut M => f y) hx
      change x * y * x⁻¹ = y at hconj
      have heq := congrArg (fun z : M => z * x) hconj
      simpa only [mul_assoc, inv_mul_cancel, mul_one] using heq.symm
    rw [hc] at hcentral
    exact hcentral
  change Nat.card (MulAut.conj : M →* MulAut M).range = _
  rw [← Nat.card_congr (MonoidHom.ofInjective hinj).toEquiv]

end CFSG.Quasithin.S152W

namespace CFSG.HardMathSupport.Dickson.Sec6.I923
open CFSG
open CFSG.ComponentClassification.OuterAutomorphisms

end CFSG.HardMathSupport.Dickson.Sec6.I923

namespace CFSG.ComponentClassification.OuterAutomorphisms

public theorem _root_.CFSG.HardMathSupport.Dickson.Sec6.I923.congr_mem_inner_iff_of_equiv {G H : Type*} [Group G] [Group H] (e : G ≃* H) (α : MulAut G) :
    MulAut.congr e α ∈ inner H ↔ α ∈ inner G := by
  rw [← inner_map_congr e]
  exact Subgroup.mem_map_iff_mem (MulAut.congr e).injective

end CFSG.ComponentClassification.OuterAutomorphisms

namespace CFSG.GH74.GLS.Stage2.Signalizer.Ivk8
open CFSG.ComponentClassification.OuterAutomorphisms

public theorem mulAut_card_le_of_outer {G H : Type*} [Group G] [Group H] [Finite G] {k : ℕ}
    (hout : Nat.card (Outer G) ≤ k) (f : G ≃* H) : Nat.card (MulAut H) ≤ k * Nat.card G := by
  rw [← Nat.card_congr (MulAut.congr f).toEquiv,
    (inner G).card_eq_card_quotient_mul_card_subgroup]
  have hinn : Nat.card (inner G) ≤ Nat.card G :=
    Nat.card_le_card_of_surjective _ (MonoidHom.rangeRestrict_surjective _)
  exact Nat.mul_le_mul hout hinn

end CFSG.GH74.GLS.Stage2.Signalizer.Ivk8

namespace CFSG.ComponentClassification.HarrisLit.L33.SR

public theorem _root_.CFSG.ComponentClassification.UnbalancedCatalog.mem_inner_of_sq_eq_one_of_odd {G : Type*} [Group G]
    (hodd : Odd (Nat.card (OuterAutomorphisms.Outer G))) {α : MulAut G} (hα : α ^ 2 = 1) :
    α ∈ OuterAutomorphisms.inner G := by
  set x : OuterAutomorphisms.Outer G := QuotientGroup.mk α
  have hx2 : x ^ 2 = 1 := by rw [← QuotientGroup.mk_pow, hα, QuotientGroup.mk_one]
  have h1 : orderOf x ∣ 2 := orderOf_dvd_of_pow_eq_one hx2
  have h2 : Odd (orderOf x) := Odd.of_dvd_nat hodd (orderOf_dvd_natCard x)
  have h3 : orderOf x = 1 := by
    rcases (Nat.dvd_prime Nat.prime_two).mp h1 with h | h
    · exact h
    · rw [h] at h2
      exact absurd h2 (by decide)
  rw [orderOf_eq_one_iff] at h3
  exact (QuotientGroup.eq_one_iff α).mp h3

end CFSG.ComponentClassification.HarrisLit.L33.SR

namespace CFSG.Sporadic.FischerOddCore
open CFSG.ComponentClassification.OuterAutomorphisms

public theorem inner_eq_top_of {G : Type*} [Group G] (h : ∀ φ : MulAut G, ∃ g : G, φ = MulAut.conj g) :
    inner G = ⊤ := by
  rw [eq_top_iff]
  intro φ _
  obtain ⟨g, rfl⟩ := h φ
  exact ⟨g, rfl⟩

end CFSG.Sporadic.FischerOddCore

namespace CFSG.LocalAnalysis.GLTheoremA
open CFSG.ComponentClassification.OuterAutomorphisms (inner Outer)
variable {S : Type} [Group S] [Finite S]

omit [Finite S] in
public theorem inner_of_pow_eq_one_of_not_dvd_outer {p : ℕ} (hp : p.Prime) (hOut : ¬ p ∣ Nat.card (Outer S))
    (α : MulAut S) (hα : α ^ p = 1) : α ∈ inner S := by
  have h1 : orderOf (QuotientGroup.mk α : Outer S) ∣ p := by
    apply orderOf_dvd_of_pow_eq_one
    rw [← QuotientGroup.mk_pow, hα]
    rfl
  have h2 := orderOf_dvd_natCard (QuotientGroup.mk α : Outer S)
  have h3 : orderOf (QuotientGroup.mk α : Outer S) = 1 := by
    rcases (Nat.dvd_prime hp).1 h1 with h | h
    · exact h
    · exact absurd (h ▸ h2) hOut
  exact (QuotientGroup.eq_one_iff α).1 (orderOf_eq_one_iff.1 h3)

end CFSG.LocalAnalysis.GLTheoremA

namespace CFSG.LargeExtraspecial.S12Insp4
open CFSG.ComponentClassification.OuterAutomorphisms (Outer inner equivalence)

end CFSG.LargeExtraspecial.S12Insp4

namespace CFSG.RankThree.PartTwo.Sec15.KL3Sub3Proof
open CFSG.ComponentClassification
open CFSG.ComponentClassification.OuterAutomorphisms (Outer inner)

public theorem _root_.CFSG.SeitzReduction.E6Pilot.card_mulAut_dvd_card_mul_card_outer (T : Type*) [Group T] :
    Nat.card (MulAut T) ∣ Nat.card T * Nat.card (Outer T) := by
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup (inner T), mul_comm]
  exact Nat.mul_dvd_mul_right (Subgroup.card_range_dvd (MulAut.conj : T →* MulAut T)) _

end CFSG.RankThree.PartTwo.Sec15.KL3Sub3Proof

namespace CFSG.Quasithin.H13.NQCat
open CFSG.ComponentClassification.OuterAutomorphisms (Outer inner equivalence)

public theorem outer_isCyclic_of_ker_eq_inner {C F : Type*} [Group C] [Group F] [IsCyclic F]
    (Θ : MulAut C →* F) (hker : Θ.ker = inner C) : IsCyclic (Outer C) :=
  isCyclic_of_injective ((QuotientGroup.kerLift Θ).comp
      (QuotientGroup.quotientMulEquivOfEq hker.symm).toMonoidHom)
    ((QuotientGroup.kerLift_injective Θ).comp
      (QuotientGroup.quotientMulEquivOfEq hker.symm).injective)

end CFSG.Quasithin.H13.NQCat

namespace CFSG.ClassicalInvolution.Q3.Q3T
open CFSG.ComponentClassification

public theorem exists_eq_conj_of_card_outer_dvd {G : Type*} [Group G] {k : ℕ}
    (h : Nat.card (OuterAutomorphisms.Outer G) ∣ 2 ^ k) (α : MulAut G)
    (hodd : Odd (orderOf α)) : ∃ g : G, α = MulAut.conj g := by
  set a : OuterAutomorphisms.Outer G := (α : MulAut G ⧸ OuterAutomorphisms.inner G) with ha
  have h1 : orderOf a ∣ 2 ^ k := (orderOf_dvd_natCard a).trans h
  have h2 : orderOf a ∣ orderOf α := orderOf_dvd_of_pow_eq_one (by
    rw [ha, ← QuotientGroup.mk_pow, pow_orderOf_eq_one, QuotientGroup.mk_one])
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp h1
  have hodd' : Odd (orderOf a) := hodd.of_dvd_nat h2
  have hj0 : j = 0 := by
    by_contra hj0
    rw [hj] at hodd'
    exact (Nat.not_even_iff_odd.mpr hodd') (Nat.even_pow.mpr ⟨even_two, hj0⟩)
  rw [hj0, pow_zero, orderOf_eq_one_iff] at hj
  obtain ⟨g, hg⟩ := (QuotientGroup.eq_one_iff α).mp hj
  exact ⟨g, hg.symm⟩

end CFSG.ClassicalInvolution.Q3.Q3T

namespace CFSG.EvenSmallLie.CatalogOrders

public theorem _root_.CFSG.OddStandard.SmallF3.Omega.ff_natCard_mulAut_le (T : Type) [Group T] [Finite T] :
    Nat.card (MulAut T) ≤
      Nat.card T * Nat.card (ComponentClassification.OuterAutomorphisms.Outer T) := by
  have h := (ComponentClassification.OuterAutomorphisms.inner T).card_mul_index
  rw [Subgroup.index_eq_card] at h
  rw [← h]
  exact Nat.mul_le_mul_right _ (Nat.le_of_dvd Nat.card_pos (Subgroup.card_range_dvd _))

end CFSG.EvenSmallLie.CatalogOrders

namespace CFSG.AGLEmbedding
open CFSG.ComponentClassification.OuterAutomorphisms

public theorem not_dvd_card_outer_of_quotient {K : Type*} [Group K] [Group.IsPerfect K] {p : ℕ}
    (h : ¬ p ∣ Nat.card (Outer (K ⧸ Subgroup.center K))) : ¬ p ∣ Nat.card (Outer K) :=
  fun hd => h (hd.trans (Subgroup.card_dvd_of_injective _ (centerQuotient_outer_injective K)))

end CFSG.AGLEmbedding

namespace CFSG.RankThree.PartTwo.Sec4.Item434SporLy
open CFSG
open CFSG.ComponentClassification.OuterAutomorphisms (Outer equivalence)

public theorem card_outer_congr_sub {W : Type*} [Group W] (J : Subgroup W) {X : Type*} [Group X]
    (e : X ≃* J) : Nat.card (Outer X) = Nat.card (Outer J) :=
  Nat.card_congr (equivalence e).toEquiv

end CFSG.RankThree.PartTwo.Sec4.Item434SporLy

namespace CFSG.ComponentClassification.HarrisLit.L33.SR
open CFSG
open Subgroup
open CFSG.ComponentClassification.OuterAutomorphisms

public theorem _root_.CFSG.EvenSporadicStandard.HSStd.Zassenhaus.ONan.outerAux_not_mem_inner {G H : Type*} [Group G] [Group H] (ψ : G ≃* H) {α : MulAut G}
    (hα : α ∉ inner G) : MulAut.congr ψ α ∉ inner H := by
  rw [← inner_map_congr ψ]
  rintro ⟨β, hβ, hβα⟩
  exact hα ((MulAut.congr ψ).injective hβα ▸ hβ)

end CFSG.ComponentClassification.HarrisLit.L33.SR

namespace CFSG.ClassicalInvolution.Q3.TA3.Frame
open CFSG
open CFSG.ComponentClassification.OuterAutomorphisms (Outer equivalence)
variable {X : Type} [Group X]

public theorem not_three_dvd_of_dvd {n : ℕ} (h : Nat.card (Outer X) ∣ n) (hn : ¬ 3 ∣ n) :
    ¬ 3 ∣ Nat.card (Outer X) := fun h3 => hn (h3.trans h)

end CFSG.ClassicalInvolution.Q3.TA3.Frame

namespace CFSG.Sporadic.Schreier.Tits
open CFSG.ComponentClassification.OuterAutomorphisms
variable {G : Type*} [Group G] {D : Subgroup G}

public theorem _root_.CFSG.LocalAnalysis.GorensteinLyons.SteinbergBK.map_center_map_subtype_eq (Q : Subgroup D) :
    ((Subgroup.center Q).map Q.subtype).map D.subtype =
      (Subgroup.center (Q.map D.subtype)).map (Q.map D.subtype).subtype := by
  set e := Q.equivMapOfInjective D.subtype D.subtype_injective
  rw [← center_map_equiv e, Subgroup.map_map, Subgroup.map_map]
  rfl

end CFSG.Sporadic.Schreier.Tits

namespace CFSG.LocalAnalysis.RankThreeTheoremC.Hyp111
open CFSG.ComponentClassification.OuterAutomorphisms

public theorem finite_outer (X : Type*) [Group X] [Finite X] : Finite (Outer X) := by
  unfold Outer
  infer_instance

end CFSG.LocalAnalysis.RankThreeTheoremC.Hyp111

namespace CFSG.ComponentClassification.GSThmB.CF23I

public theorem mem_inner_of_congr {X Y : Type*} [Group X] [Group Y] (e : X ≃* Y) {φ : MulAut X}
    (h : MulAut.congr e φ ∈ OuterAutomorphisms.inner Y) : φ ∈ OuterAutomorphisms.inner X := by
  rw [← OuterAutomorphisms.inner_map_congr e] at h
  obtain ⟨ψ, hψ, he⟩ := h
  rwa [(MulAut.congr e).injective he] at hψ

end CFSG.ComponentClassification.GSThmB.CF23I

namespace CFSG.EvenSmallLie.UnitarySix.YamadaEnd
open Subgroup
open CFSG.ComponentClassification.OuterAutomorphisms (Outer)

public theorem card_mulAut_dvd {X : Type} [Group X] [Finite X] :
    Nat.card (MulAut X) ∣ Nat.card (Outer X) * Nat.card X := by
  have : Finite (MulAut X) :=
    Finite.of_injective (fun e : MulAut X => (e : X → X)) fun a b hab => MulEquiv.ext (congrFun hab)
  rw [card_eq_card_quotient_mul_card_subgroup
    (CFSG.ComponentClassification.OuterAutomorphisms.inner X)]
  refine Nat.mul_dvd_mul_left _ ?_
  change Nat.card (MulAut.conj : X →* MulAut X).range ∣ _
  rw [← Subgroup.index_ker]
  exact Subgroup.index_dvd_card _

end CFSG.EvenSmallLie.UnitarySix.YamadaEnd

namespace CFSG.ComponentClassification.BMCase
open CFSG.ComponentClassification.OuterAutomorphisms
variable {G : Type*} [Group G]

public theorem subsingleton_outer_of_inner (h : ∀ α : MulAut G, ∃ g : G, α = MulAut.conj g) :
    Subsingleton (Outer G) := by
  refine ⟨fun a b => ?_⟩
  induction a using QuotientGroup.induction_on with
  | H α =>
    induction b using QuotientGroup.induction_on with
    | H β =>
      rw [QuotientGroup.eq]
      obtain ⟨g, hg⟩ := h (α⁻¹ * β)
      exact ⟨g, hg.symm⟩

end CFSG.ComponentClassification.BMCase

namespace CFSG.GGQ2Prime
open Subgroup
open CFSG.ComponentClassification.OuterAutomorphisms

public theorem inner_of_card_outer_dvd_two {L : Type*} [Group L] [Finite L]
    (hL : Nat.card (Outer L) ∣ 2) {ζ : MulAut L} (hζ : ζ ^ 3 = 1) {Q : Subgroup (MulAut L)}
    (hQ : Nat.card Q = 4) (hζQ : ζ ∈ normalizer (Q : Set (MulAut L)))
    (hfpf : ∀ q ∈ Q, ζ * q * ζ⁻¹ = q → q = 1) : ζ ∈ inner L ∧ Q ≤ inner L := by
  have : Finite (MulAut L) :=
    Finite.of_injective (fun e : MulAut L => (e : L → L)) fun a b h => MulEquiv.ext (congrFun h)
  set π := QuotientGroup.mk' (inner L)
  have hπ : ∀ g, π g = 1 ↔ g ∈ inner L := fun g => QuotientGroup.eq_one_iff g
  refine ⟨?_, ?_⟩
  · have h3 : π ζ ^ 3 = 1 := by rw [← map_pow, hζ, map_one]
    have h2 : π ζ ^ 2 = 1 :=
      orderOf_dvd_iff_pow_eq_one.1 ((orderOf_dvd_natCard (π ζ)).trans hL)
    have h1 : π ζ = 1 := by
      have : π ζ = π ζ ^ 3 * (π ζ ^ 2)⁻¹ := by group
      rw [this, h3, h2, inv_one, one_mul]
    exact (hπ ζ).1 h1
  · let πQ : Q →* Outer L := π.comp Q.subtype
    have hkr := Subgroup.card_ker_mul_card_range πQ
    have hrange : Nat.card πQ.range ∣ 2 := (card_subgroup_dvd_card _).trans hL
    have hmemker : ∀ q : Q, q ∈ πQ.ker ↔ (q : MulAut L) ∈ inner L := fun q => hπ q
    rw [hQ] at hkr
    have hker : Nat.card πQ.ker = 4 ∨ Nat.card πQ.ker = 2 := by
      rcases (Nat.dvd_prime Nat.prime_two).1 hrange with h | h <;> rw [h] at hkr <;> omega
    rcases hker with h4 | h2
    · have htop : πQ.ker = ⊤ := Subgroup.eq_top_of_card_eq _ (h4.trans hQ.symm)
      intro q hq
      exact (hmemker ⟨q, hq⟩).1 (htop ▸ mem_top _)
    · exfalso
      obtain ⟨x, hx1, hxu⟩ := (Nat.card_eq_two_iff' (1 : πQ.ker)).1 h2
      have hxinn : ((x : Q) : MulAut L) ∈ inner L := (hmemker x).1 x.2
      set q : MulAut L := ((x : Q) : MulAut L)
      have hqQ : q ∈ Q := (x : Q).2
      have hq1 : q ≠ 1 := fun h => hx1 (Subtype.ext (Subtype.ext h))
      have hq'Q : ζ * q * ζ⁻¹ ∈ Q := (mem_normalizer_iff.1 hζQ q).1 hqQ
      have hq'inn : ζ * q * ζ⁻¹ ∈ inner L := (inner_normal L).conj_mem q hxinn ζ
      let x' : πQ.ker := ⟨⟨ζ * q * ζ⁻¹, hq'Q⟩, (hmemker _).2 hq'inn⟩
      have hx'1 : x' ≠ 1 := fun h => hq1 (by
        have h' : ζ * q * ζ⁻¹ = 1 := congrArg (fun u : πQ.ker => ((u : Q) : MulAut L)) h
        calc q = ζ⁻¹ * (ζ * q * ζ⁻¹) * ζ := by group
          _ = 1 := by rw [h']; group)
      have hxx : x' = x := hxu x' hx'1
      have hfix : ζ * q * ζ⁻¹ = q := congrArg (fun u : πQ.ker => ((u : Q) : MulAut L)) hxx
      exact hq1 (hfpf q hqQ hfix)

end CFSG.GGQ2Prime

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo.Inputs1719.UCTenSeven
open Subgroup
open scoped commutatorElement

public lemma conjNormal_not_mem_inner {A : Type} [Group A] {L : Subgroup A} [L.Normal]
    (hCL : centralizer (L : Set A) = ⊥) {d : A} (hdL : d ∉ L) :
    (MulAut.conjNormal d : MulAut ↥L) ∉
      CFSG.ComponentClassification.OuterAutomorphisms.inner ↥L := by
  rintro ⟨y, hy⟩
  have hcomm : ∀ x : ↥L, (x : A) * ((y : A)⁻¹ * d) = ((y : A)⁻¹ * d) * (x : A) := by
    intro x
    have h := congrArg (fun (f : MulAut ↥L) => ((f x : ↥L) : A)) hy
    simp only [MulAut.conj_apply, MulAut.conjNormal_apply, Subgroup.coe_mul,
      Subgroup.coe_inv] at h
    calc (x : A) * ((y : A)⁻¹ * d)
        = (y : A)⁻¹ * ((y : A) * (x : A) * (y : A)⁻¹) * d := by group
      _ = (y : A)⁻¹ * (d * (x : A) * d⁻¹) * d := by rw [h]
      _ = ((y : A)⁻¹ * d) * (x : A) := by group
  have hz : ((y : A)⁻¹ * d) ∈ centralizer (L : Set A) := by
    rw [Subgroup.mem_centralizer_iff]
    intro w hw
    exact hcomm ⟨w, hw⟩
  rw [hCL, Subgroup.mem_bot] at hz
  apply hdL
  have hd : d = (y : A) := by
    calc d = (y : A) * ((y : A)⁻¹ * d) := by group
      _ = (y : A) * 1 := by rw [hz]
      _ = (y : A) := mul_one _
  rw [hd]
  exact y.2

end CFSG.LocalAnalysis.UniquenessCase.PartTwo.Inputs1719.UCTenSeven

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo.Inputs1719.UCTenSeven
open Subgroup
open scoped commutatorElement
open CFSG.ComponentClassification.OuterAutomorphisms (Outer inner)

public theorem mem_of_conjNormal_mem_inner {A : Type} [Group A] {L : Subgroup A} [L.Normal]
    (hCL : centralizer (L : Set A) = ⊥) {a : A} (ha : (MulAut.conjNormal a : MulAut ↥L) ∈ inner ↥L) :
    a ∈ L := by
  obtain ⟨y, hy⟩ := MonoidHom.mem_range.mp
    (show (MulAut.conjNormal a : MulAut ↥L) ∈
      (MulAut.conj : ↥L →* MulAut ↥L).range from ha)
  have hcomm : ∀ x : ↥L, (x : A) * ((y : A)⁻¹ * a) = ((y : A)⁻¹ * a) * (x : A) := by
    intro x
    have h := congrArg (fun (f : MulAut ↥L) => ((f x : ↥L) : A)) hy
    simp only [MulAut.conj_apply, MulAut.conjNormal_apply, Subgroup.coe_mul,
      Subgroup.coe_inv] at h
    calc (x : A) * ((y : A)⁻¹ * a)
        = (y : A)⁻¹ * ((y : A) * (x : A) * (y : A)⁻¹) * a := by group
      _ = (y : A)⁻¹ * (a * (x : A) * a⁻¹) * a := by rw [h]
      _ = ((y : A)⁻¹ * a) * (x : A) := by group
  have hz : ((y : A)⁻¹ * a) ∈ centralizer (L : Set A) := by
    rw [Subgroup.mem_centralizer_iff]
    intro w hw
    exact hcomm ⟨w, hw⟩
  rw [hCL, Subgroup.mem_bot] at hz
  have ha' : a = (y : A) := by
    calc a = (y : A) * ((y : A)⁻¹ * a) := by group
      _ = (y : A) * 1 := by rw [hz]
      _ = (y : A) := mul_one _
  rw [ha']
  exact y.2

end CFSG.LocalAnalysis.UniquenessCase.PartTwo.Inputs1719.UCTenSeven

namespace CFSG.RankThree.PartTwo.Sec4.Sporadic
open CFSG
open Subgroup
variable {G : Type*} {G' : Type*} [Group G] [Group G']

public theorem map_map_conj (φ : G ≃* G') (X : Subgroup G) :
    (X.map φ.toMonoidHom).map (MulAut.conj : G' →* MulAut G') =
      (X.map (MulAut.conj : G →* MulAut G)).map (MulAut.congr φ).toMonoidHom := by
  rw [Subgroup.map_map, Subgroup.map_map]
  congr 1
  ext g
  simp only [MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom, Function.comp_apply]
  rw [CFSG.ComponentClassification.OuterAutomorphisms.congr_conj]

end CFSG.RankThree.PartTwo.Sec4.Sporadic

namespace CFSG.LocalAnalysis.GLTheoremA.KDRank3SmallF3
open CFSG.ComponentClassification.OuterAutomorphisms

public theorem isCyclic_outer_of_equiv {S T : Type} [Group S] [Group T] (e : S ≃* T)
    (h : IsCyclic (Outer T)) : IsCyclic (Outer S) :=
  (MulEquiv.isCyclic (CFSG.ComponentClassification.OuterAutomorphisms.equivalence e)).2 h

end CFSG.LocalAnalysis.GLTheoremA.KDRank3SmallF3

namespace CFSG.ComponentClassification.RankTwoExceptional
open Subgroup
open CFSG.ComponentClassification.OuterAutomorphisms (Outer inner)

public theorem outer_comm_of_ker_eq_inner {C N : Type*} [Group C] [Group N] (Θ : MulAut C →* N)
    (hN : ∀ a b : N, a * b = b * a) (hker : Θ.ker = inner C) (x y : Outer C) :
    x * y = y * x := by
  have hle : inner C ≤ Θ.ker := hker.ge
  have hinj : Function.Injective (QuotientGroup.lift (inner C) Θ hle) := by
    rw [← MonoidHom.ker_eq_bot_iff, QuotientGroup.ker_lift, hker, QuotientGroup.map_mk'_self]
  apply hinj
  rw [map_mul, map_mul]
  exact hN _ _

end CFSG.ComponentClassification.RankTwoExceptional
