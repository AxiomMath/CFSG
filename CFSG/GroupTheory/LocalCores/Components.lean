module

public import CFSG.Foundations.QuasisimpleMulEquiv
import CFSG.Shared.Mathlib.Algebra.Group.Subgroup.Map

public section

namespace CFSG.LocalCores

open Subgroup

universe u

section Quasisimple

variable {G : Type*} [Group G]

theorem perfect_double_commutator {P X : Subgroup G} (hP : Group.IsPerfect P)
    (h : ⁅⁅P, X⁆, P⁆ = ⊥) : ⁅P, X⁆ = ⊥ := by
  have h2 : ⁅⁅X, P⁆, P⁆ = ⊥ := by
    rw [Subgroup.commutator_comm X P]
    exact h
  have h3 := Subgroup.commutator_commutator_eq_bot_of_rotate (H₁ := P) (H₂ := P) (H₃ := X) h h2
  rwa [Subgroup.isPerfect_iff.mp hP] at h3

end Quasisimple

section Components

variable {G : Type*} [Group G]

theorem component_overgroup {K H : Subgroup G} (hK : IsComponent K) (hKH : K ≤ H) :
    IsComponent (K.subgroupOf H) :=
  ⟨isQuasisimple_of_mulEquiv (Subgroup.subgroupOfEquivOfLe hKH).symm hK.1, hK.2.subgroupOf⟩

theorem component_isomorphism {H : Type*} [Group H] (f : G ≃* H) :
    (∀ K : Subgroup G, IsComponent K ↔ IsComponent (K.map f.toMonoidHom)) ∧
      Set.BijOn (fun K : Subgroup G => K.map f.toMonoidHom) {K | IsComponent K}
        {L | IsComponent L} := by
  have hiff : ∀ K : Subgroup G, IsComponent K ↔ IsComponent (K.map f.toMonoidHom) :=
    fun K => ⟨fun hK => isComponent_map_mulEquiv f hK, fun hK => by
      simpa only [LargeEvenClassification.Helpers.subgroup_map_inverse_mulEquiv] using isComponent_map_mulEquiv f.symm hK⟩
  refine ⟨hiff, fun K hK => (hiff K).mp hK, fun K _ L _ h => ?_, fun L hL => ?_⟩
  · exact Subgroup.map_injective f.injective h
  · refine ⟨L.map f.symm.toMonoidHom, isComponent_map_mulEquiv f.symm hL, ?_⟩
    have := LargeEvenClassification.Helpers.subgroup_map_inverse_mulEquiv f.symm L
    simpa only [MulEquiv.symm_symm] using this

theorem commutator_inf_eq_bot_of_subgroupOf {K H L : Subgroup G} (hKL : K ≤ L)
    (h : ⁅K.subgroupOf L, H.subgroupOf L⁆ = ⊥) : ⁅K, H ⊓ L⁆ = ⊥ := by
  have := congrArg (Subgroup.map L.subtype) h
  rwa [Subgroup.map_commutator, Subgroup.subgroupOf_map_subtype, Subgroup.subgroupOf_map_subtype,
    inf_eq_left.mpr hKL, Subgroup.map_bot] at this

end Components

section Dichotomy

theorem component_normal_subgroup_aux (n : ℕ) :
    ∀ (G : Type u) [Group G] [Finite G], Nat.card G = n → ∀ {K N : Subgroup G},
      IsComponent K → N.Normal → K ≤ N ∨ ⁅K, N⁆ = ⊥ := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro G _ _ hcard K N hK hN
  by_cases hKtop : K = ⊤
  · subst hKtop
    have hQ : IsQuasisimple G := isQuasisimple_of_mulEquiv Subgroup.topEquiv hK.1
    rcases quasisimple_normal_subgroups hQ hN with h | h
    · exact Or.inl (le_of_eq h.symm)
    · exact Or.inr (Subgroup.commutator_top_left_eq_bot_iff_le_center.mpr h)
  obtain ⟨M, hMn, hKM, hMlt⟩ := hK.2.lt_normal.resolve_left hKtop
  have hMcard : Nat.card M < n := by
    rw [← hcard, ← Subgroup.card_top (G := G)]
    exact Subgroup.card_lt_of_lt hMlt
  rcases ih _ hMcard M rfl (component_overgroup hK hKM) (hN.subgroupOf M) with h | h
  · exact Or.inl (le_of_subgroupOf_le hKM h)
  · right
    have hKNM : ⁅K, N ⊓ M⁆ = ⊥ := commutator_inf_eq_bot_of_subgroupOf hKM h
    have hle : ⁅K, N⁆ ≤ N ⊓ M := by
      have : ⁅K, N⁆ ≤ ⁅M, N⁆ := Subgroup.commutator_mono hKM le_rfl
      exact this.trans ((Subgroup.commutator_le_inf M N).trans (inf_comm M N).le)
    have hP : Group.IsPerfect K := hK.1.1
    refine perfect_double_commutator hP (le_bot_iff.mp ?_)
    calc ⁅⁅K, N⁆, K⁆ ≤ ⁅N ⊓ M, K⁆ := Subgroup.commutator_mono hle le_rfl
      _ = ⁅K, N ⊓ M⁆ := Subgroup.commutator_comm _ _
      _ = ⊥ := hKNM

variable {G : Type u} [Group G]

theorem component_normal_subgroup [Finite G] {K N : Subgroup G} (hK : IsComponent K)
    (hN : N.Normal) : K ≤ N ∨ ⁅K, N⁆ = ⊥ :=
  component_normal_subgroup_aux _ G rfl hK hN

theorem component_subnormal_subgroup [Finite G] {K U : Subgroup G} (hK : IsComponent K)
    (hU : U.IsSubnormal) : K ≤ U ∨ ⁅K, U⁆ = ⊥ := by
  induction hU with
  | top => exact Or.inl le_top
  | step A L hAL _ hAn ih =>
    rcases ih with hKL | hKL
    · rcases component_normal_subgroup (component_overgroup hK hKL) hAn with h | h
      · exact Or.inl (le_of_subgroupOf_le hKL h)
      · right
        have := commutator_inf_eq_bot_of_subgroupOf hKL h
        rwa [inf_eq_left.mpr hAL] at this
    · exact Or.inr (le_bot_iff.mp (hKL ▸ Subgroup.commutator_mono le_rfl hAL))

theorem component_solvable_centralizer [Finite G] {R : Subgroup G} (hRs : Group.IsSolvable R)
    (hR : R.IsSubnormal) : (∀ K : Subgroup G, IsComponent K → ⁅K, R⁆ = ⊥) ∧ ⁅layer G, R⁆ = ⊥ := by
  have hK : ∀ K : Subgroup G, IsComponent K → ⁅K, R⁆ = ⊥ := by
    intro K hK
    rcases component_subnormal_subgroup hK hR with h | h
    · exfalso
      have : Group.IsSolvable K :=
        Group.isSolvable_of_isSolvable_injective (Subgroup.inclusion_injective h)
      have : Nontrivial K := isQuasisimple_nontrivial hK.1
      have : Group.IsPerfect K := hK.1.1
      exact Group.IsPerfect.not_isSolvable K inferInstance
    · exact h
  refine ⟨hK, Subgroup.commutator_eq_bot_iff_le_centralizer.mpr (sSup_le fun K hKc => ?_)⟩
  exact Subgroup.commutator_eq_bot_iff_le_centralizer.mp (hK K hKc)

theorem distinct_components_commute [Finite G] {K L : Subgroup G} (hK : IsComponent K)
    (hL : IsComponent L) : K = L ∨ ⁅K, L⁆ = ⊥ := by
  rcases component_subnormal_subgroup hK hL.2 with hKL | h
  · rcases component_subnormal_subgroup hL hK.2 with hLK | h'
    · exact Or.inl (le_antisymm hKL hLK)
    · right
      rw [Subgroup.commutator_comm]
      exact h'
  · exact Or.inr h

end Dichotomy

section Layer

variable {G : Type*} [Group G]

theorem layer_characteristic : (layer G).Characteristic := by
  rw [Subgroup.characteristic_iff_map_eq]
  intro φ
  have hbij := (component_isomorphism φ).2
  change MulEquiv.mapSubgroup φ (sSup {K : Subgroup G | IsComponent K}) = layer G
  rw [OrderIso.map_sSup, ← sSup_image]
  exact congrArg sSup hbij.image_eq

theorem fitting_layer_commute [Finite G] : ⁅fittingSubgroup G, layer G⁆ = ⊥ := by
  rw [Subgroup.commutator_comm]
  exact (component_solvable_centralizer (G := G) inferInstance
    fittingSubgroup_normal.isSubnormal).2

theorem generalized_fitting_characteristic :
    (generalizedFitting G).Characteristic ∧ (generalizedFitting G).Normal := by
  have hc : (generalizedFitting G).Characteristic := by
    rw [Subgroup.characteristic_iff_map_eq]
    intro φ
    have h1 := Subgroup.characteristic_iff_map_eq.mp fittingSubgroup_characteristic φ
    have h2 := Subgroup.characteristic_iff_map_eq.mp layer_characteristic φ
    change (fittingSubgroup G ⊔ layer G).map φ.toMonoidHom = fittingSubgroup G ⊔ layer G
    rw [Subgroup.map_sup, h1, h2]
  exact ⟨hc, inferInstance⟩

end Layer

end CFSG.LocalCores

end

namespace CFSG.Monster.B.CTIB
open Subgroup

end CFSG.Monster.B.CTIB

namespace CFSG.WholeGroup

public theorem _root_.CFSG.Semidihedral.PerfectLayerNormalization.isomorphism_maps_actual_layer {A B : Type*} [Group A] [Group B] (e : A ≃* B) :
    (layer A).map e.toMonoidHom = layer B := by
  have hbij := (LocalCores.component_isomorphism e).2
  change MulEquiv.mapSubgroup e (sSup {K : Subgroup A | IsComponent K}) = layer B
  rw [OrderIso.map_sSup, ← sSup_image]
  exact congrArg sSup hbij.image_eq

end CFSG.WholeGroup

namespace CFSG.WholeGroup
variable {G : Type*} [Group G]

public theorem center_layer_le_fittingSubgroup :
    (Subgroup.center (layer G)).map (layer G).subtype ≤ fittingSubgroup G := by
  have := LocalCores.layer_characteristic (G := G)
  have : ((Subgroup.center (layer G)).map (layer G).subtype).Normal :=
    ConjAct.normal_of_characteristic_of_normal
  have : Group.IsNilpotent ((Subgroup.center (layer G)).map (layer G).subtype) :=
    (Group.isNilpotent_congr ((Subgroup.center (layer G)).equivMapOfInjective
      (layer G).subtype (layer G).subtype_injective)).mp inferInstance
  exact le_sSup ⟨inferInstance, inferInstance⟩

end CFSG.WholeGroup

namespace CFSG.GH74.GLS.Stage1.Thm3.Sec6.L65
open Subgroup
open CFSG
open scoped commutatorElement
variable {F : Type*} {C : Type*} [Group F] [Group C]

public theorem isComponent_map_of_injective_of_normal (φ : F →* C) (hφ : Function.Injective φ)
    (hn : φ.range.Normal) {B : Subgroup F} (hB : CFSG.IsComponent B) :
    CFSG.IsComponent (B.map φ) := by
  refine ⟨LocalCores.isQuasisimple_of_mulEquiv (B.equivMapOfInjective φ hφ) hB.1, ?_⟩
  have h1 : (B.map φ.rangeRestrict).IsSubnormal := hB.2.map φ.rangeRestrict_surjective
  have h2 := Subgroup.IsSubnormal.trans' h1 hn.isSubnormal
  rwa [Subgroup.map_map, MonoidHom.subtype_comp_rangeRestrict] at h2

end CFSG.GH74.GLS.Stage1.Thm3.Sec6.L65

namespace CFSG.Quasithin.H13.NQBlock
open Subgroup

public theorem commutator_eq_bot_of_component_le_normalizer {G : Type*} [Group G] [Finite G]
    {J Y : Subgroup G} (hJ : CFSG.IsComponent J) (hYs : Group.IsSolvable Y)
    (hJY : J ≤ normalizer (Y : Set G)) : ⁅J, Y⁆ = ⊥ := by
  have hYN : Y ≤ J ⊔ Y := le_sup_right
  have hJN : J ≤ J ⊔ Y := le_sup_left
  have hnorm : (Y.subgroupOf (J ⊔ Y)).Normal :=
    (normal_subgroupOf_iff_le_normalizer hYN).mpr (sup_le hJY le_normalizer)
  have hRs : Group.IsSolvable (Y.subgroupOf (J ⊔ Y)) :=
    Group.isSolvable_of_isSolvable_injective (f := (subgroupOfEquivOfLe hYN).toMonoidHom)
      (subgroupOfEquivOfLe hYN).injective
  have h := (CFSG.LocalCores.component_solvable_centralizer hRs hnorm.isSubnormal).1
    (J.subgroupOf (J ⊔ Y)) (CFSG.LocalCores.component_overgroup hJ hJN)
  have h2 := congrArg (Subgroup.map (J ⊔ Y).subtype) h
  rwa [map_commutator, subgroupOf_map_subtype, subgroupOf_map_subtype, inf_eq_left.mpr hJN,
    inf_eq_left.mpr hYN, Subgroup.map_bot] at h2

end CFSG.Quasithin.H13.NQBlock

namespace CFSG.Quasithin.H13.M338
open scoped commutatorElement
variable {V : Type} [CommGroup V] {K : Subgroup (MulAut V)}

public theorem _root_.CFSG.Quasithin.C116Three.case3_not_solvable (hq : CFSG.IsQuasisimple ↥K) : ¬ Group.IsSolvable ↥K := by
  intro hs
  have : Group.IsPerfect ↥K := hq.1
  have : Nontrivial ↥K := CFSG.LocalCores.isQuasisimple_nontrivial hq
  exact Group.IsPerfect.not_isSolvable ↥K hs

end CFSG.Quasithin.H13.M338

namespace CFSG.GH74.Generic.BProg.B2.WeakSigCaseB
open CFSG
open Subgroup
variable {Y : Type} [Group Y]

public theorem _root_.CFSG.GH74.GLS.Stage2.Final.Thm6.SL2Bound.bar_isComponent_conjugate {L : Subgroup Y} (hL : IsComponent L) (g : Y) :
    IsComponent (conjugate L g) :=
  CFSG.LocalCores.isComponent_map_mulEquiv (MulAut.conj g⁻¹) hL

end CFSG.GH74.Generic.BProg.B2.WeakSigCaseB

namespace CFSG.ClassicalInvolution.Asc77.AscThmA
open CFSG
open CFSG.LocalCores
open scoped commutatorElement MatrixGroups
variable {G : Type} [Group G]

public theorem _root_.CFSG.LocalAnalysis.GLTheoremA.commute_of_comp_ne [Finite G] {L L' : Subgroup G} (hL : IsComponent L) (hL' : IsComponent L')
    (hne : L ≠ L') {x y : G} (hx : x ∈ L) (hy : y ∈ L') : x * y = y * x := by
  rcases distinct_components_commute hL hL' with h | h
  · exact absurd h hne
  · exact (Subgroup.mem_centralizer_iff.mp (Subgroup.commutator_eq_bot_iff_le_centralizer.mp h hx)
      y hy).symm

end CFSG.ClassicalInvolution.Asc77.AscThmA

namespace CFSG.RankThree.PartTwo.Sec4

public theorem ys03_I02_isComponent_eq_of_le {X : Type} [Group X] [Finite X] {T S : Subgroup X}
    (hT : CFSG.IsComponent T) (hS : CFSG.IsComponent S) (hTS : T ≤ S) : T = S := by
  by_contra hne
  rcases CFSG.LocalCores.distinct_components_commute hT hS with hEq | hcomm
  · exact hne hEq
  · have hTC : T ≤ Subgroup.centralizer (S : Set X) :=
      Subgroup.commutator_eq_bot_iff_le_centralizer.mp hcomm
    have hcomm_T : ∀ x y : T, x * y = y * x := by
      intro x y
      apply Subtype.ext
      have h1 := Subgroup.mem_centralizer_iff.mp (hTC x.2) (y : X) (hTS y.2)
      simp only [Subgroup.coe_mul]
      exact h1.symm
    rcases hT.1 with ⟨_, _, a, b, hab⟩
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective b
    exact hab (by rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, hcomm_T x y])

end CFSG.RankThree.PartTwo.Sec4

namespace CFSG.LocalAnalysis.RankThreeTheoremC

public theorem normal_centralizer_layer (X : Type*) [Group X] :
    (Subgroup.centralizer (CFSG.layer X : Set X)).Normal :=
  have : (CFSG.layer X).Characteristic := CFSG.LocalCores.layer_characteristic
  Subgroup.normal_centralizer

end CFSG.LocalAnalysis.RankThreeTheoremC

namespace CFSG.LocalAnalysis.RankThreeTheoremC
open Subgroup
variable {X : Type} [Group X] [Finite X]

public theorem thc_le_centralizer {L₁ L₂ : Subgroup X} (h₁ : CFSG.IsComponent L₁)
    (h₂ : CFSG.IsComponent L₂) (hne : L₁ ≠ L₂) : L₁ ≤ centralizer (L₂ : Set X) :=
  commutator_eq_bot_iff_le_centralizer.mp
    ((CFSG.LocalCores.distinct_components_commute h₁ h₂).resolve_left hne)

end CFSG.LocalAnalysis.RankThreeTheoremC

namespace CFSG.GH74.Uniqueness.SU.K.R4
open Subgroup
open CFSG
open CFSG.LocalCores

public theorem _root_.CFSG.LocalAnalysis.RankFourTheoremC.PEmpty.L6KD.layer_normal_of_group (H : Type) [Group H] : (layer H).Normal := by
  have : (layer H).Characteristic := layer_characteristic
  infer_instance

end CFSG.GH74.Uniqueness.SU.K.R4

namespace CFSG.RankThree.PartTwo.Sec15.Sylow155R3
variable {Q : Type} [Group Q]

public theorem _root_.CFSG.RankThree.GF2n.Stroth80.comm_of_ne_component [Finite Q] {J₁ J₂ : Subgroup Q} (h₁ : CFSG.IsComponent J₁)
    (h₂ : CFSG.IsComponent J₂) (hne : J₁ ≠ J₂) : ∀ a ∈ J₁, ∀ b ∈ J₂, a * b = b * a := by
  rcases CFSG.LocalCores.distinct_components_commute h₁ h₂ with h | h
  · exact absurd h hne
  · intro a ha b hb
    exact (Subgroup.mem_centralizer_iff.mp
      (Subgroup.commutator_eq_bot_iff_le_centralizer.mp h ha) b hb).symm

end CFSG.RankThree.PartTwo.Sec15.Sylow155R3

namespace CFSG.LocalAnalysis.AGL81TheoremCD.Section15

public theorem _root_.CFSG.Quasithin.RonanE42.isComponent_commute_of_ne' {X : Type*} [Group X] [Finite X]
    {L M : Subgroup X}
    (hL : CFSG.IsComponent L) (hM : CFSG.IsComponent M) (hne : L ≠ M) {a b : X}
    (ha : a ∈ L) (hb : b ∈ M) : a * b = b * a := by
  rcases CFSG.LocalCores.distinct_components_commute hL hM with h | h
  · exact (hne h).elim
  · have hc : L ≤ Subgroup.centralizer (M : Set X) :=
      Subgroup.commutator_eq_bot_iff_le_centralizer.mp h
    exact (Subgroup.mem_centralizer_iff.mp (hc ha) b hb).symm

end CFSG.LocalAnalysis.AGL81TheoremCD.Section15

namespace CFSG.RankThree.PartTwo.Sec14.Liebeck1418Bridge

end CFSG.RankThree.PartTwo.Sec14.Liebeck1418Bridge

namespace CFSG.Sporadic.Co2Schreier

public theorem no_component_of_equiv {A B : Type*} [Group A] [Group B] (e : A ≃* B)
    (h : ∀ K : Subgroup B, ¬ CFSG.IsComponent K) (K : Subgroup A) : ¬ CFSG.IsComponent K :=
  fun hK => h _ (CFSG.LocalCores.isComponent_map_mulEquiv e hK)

end CFSG.Sporadic.Co2Schreier

namespace CFSG.GH74.E2
open Subgroup
variable {G : Type*} [Group G]

public theorem _root_.CFSG.GH74.GLS.LU.Local.isComponent_subgroupOf_iff' {K M H : Subgroup G} (hMH : M ≤ H) :
    CFSG.IsComponent ((K.subgroupOf H).subgroupOf (M.subgroupOf H)) ↔
      CFSG.IsComponent (K.subgroupOf M) := by
  let e : ↥(M.subgroupOf H) ≃* ↥M := Subgroup.subgroupOfEquivOfLe hMH
  have hmap : ((K.subgroupOf H).subgroupOf (M.subgroupOf H)).map e.toMonoidHom =
      K.subgroupOf M := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro hy
      exact ⟨e.symm y, hy, e.apply_symm_apply y⟩
  rw [(CFSG.LocalCores.component_isomorphism e).1, hmap]

end CFSG.GH74.E2

namespace CFSG.GH74.GLS.Stage2.Local.Prop28

public theorem false_of_component_isSolvable {X : Type} [Group X] {K : Subgroup X} (hK : IsComponent K)
    (hs : Group.IsSolvable ↥K) : False := by
  have : Nontrivial ↥K := CFSG.LocalCores.isQuasisimple_nontrivial hK.1
  have : Group.IsPerfect ↥K := hK.1.1
  exact Group.IsPerfect.not_isSolvable ↥K inferInstance

end CFSG.GH74.GLS.Stage2.Local.Prop28

namespace CFSG.RankThree.GF2n.Stroth80
open CFSG
open scoped commutatorElement
variable {X : Type} [Group X] [Finite X]

omit [Finite X] in
public theorem endg_isComponent_map_subtype {U : Subgroup X} (hU : U.Normal) {K : Subgroup ↥U}
    (hK : IsComponent K) : IsComponent (K.map U.subtype) := by
  refine ⟨CFSG.LocalCores.isQuasisimple_of_mulEquiv
    (K.equivMapOfInjective U.subtype U.subtype_injective) hK.1, ?_⟩
  refine Subgroup.IsSubnormal.trans (K := U) ?_ ?_ hU.isSubnormal
  · rintro _ ⟨x, -, rfl⟩
    exact x.2
  · have : (K.map U.subtype).subgroupOf U = K :=
      Subgroup.comap_map_eq_self_of_injective U.subtype_injective K
    rw [this]
    exact hK.2

end CFSG.RankThree.GF2n.Stroth80

namespace CFSG.GH74.GLS.Stage2.Signalizer.Odd87
open Subgroup
open CFSG
open scoped commutatorElement
variable {A : Type} [Group A]

public theorem _root_.CFSG.RankThree.PartTwo.Sec4.dmr_conj_isComponent {J : Subgroup A} (hJ : IsComponent J) (g : A) :
    IsComponent (J.map (MulAut.conj g).toMonoidHom) :=
  CFSG.LocalCores.isComponent_map_mulEquiv (MulAut.conj g) hJ

end CFSG.GH74.GLS.Stage2.Signalizer.Odd87

namespace CFSG.OddStandard.Solomon75

public theorem sk_isComponent_of_pc {G : Type} [Group G] [Finite G] (hO : pPrimeCore 2 G = ⊥)
    {L : Subgroup G} (hL : IsPComponent 2 L) : IsComponent L := by
  obtain ⟨K, hK, -, hmap, -⟩ := hL
  let e : G ⧸ pPrimeCore 2 G ≃* G :=
    (QuotientGroup.quotientMulEquivOfEq hO).trans QuotientGroup.quotientBot
  have hcomp : e.toMonoidHom.comp (QuotientGroup.mk' (pPrimeCore 2 G)) = MonoidHom.id G := by
    ext g
    rfl
  have he : K.map e.toMonoidHom = L := by
    rw [← hmap, Subgroup.map_map, hcomp, Subgroup.map_id]
  rw [← he]
  exact LocalCores.isComponent_map_mulEquiv e hK

end CFSG.OddStandard.Solomon75

namespace CFSG.GH74.Generic.S1.Exo
open CFSG
open Subgroup

public theorem nb_pPrimeCore_eq_bot_of_center {K : Type} [Group K] [Finite K] (hq : IsQuasisimple K)
    (hZ : IsPGroup 2 ↥(center K)) (hne : center K ≠ ⊥) : pPrimeCore 2 K = ⊥ := by
  have hodd : Nat.Coprime 2 (Nat.card (pPrimeCore 2 K)) := pPrimeCore_coprime_card
  rcases CFSG.LocalCores.quasisimple_normal_subgroups hq
      (pPrimeCore_normal (p := 2) (G := K)) with h | h
  ·
    exfalso
    rw [h, Subgroup.card_top] at hodd
    obtain ⟨n, hn⟩ := (IsPGroup.iff_card).1 hZ
    have hn0 : n ≠ 0 := by
      rintro rfl
      apply hne
      rw [pow_zero] at hn
      exact (Subgroup.card_eq_one).1 hn
    have h2 : 2 ∣ Nat.card K :=
      (dvd_pow_self 2 hn0).trans (hn ▸ Subgroup.card_subgroup_dvd_card (center K))
    exact absurd (Nat.Coprime.eq_one_of_dvd hodd h2) (by norm_num)
  ·
    have h2 : IsPGroup 2 (pPrimeCore 2 K) := hZ.to_le h
    obtain ⟨n, hn⟩ := (IsPGroup.iff_card).1 h2
    have hn0 : n = 0 := by
      by_contra hn0
      have h3 : 2 ∣ Nat.card (pPrimeCore 2 K) := hn ▸ dvd_pow_self 2 hn0
      exact absurd (Nat.Coprime.eq_one_of_dvd hodd h3) (by norm_num)
    rw [hn0, pow_zero] at hn
    exact Subgroup.card_eq_one.1 hn

end CFSG.GH74.Generic.S1.Exo

namespace CFSG.RankThree.PartTwo.Sec15.Liebeck155R1T150.Pump

public theorem _root_.CFSG.RankThree.PartTwo.Sec4.Item426.eq_top_of_isPerfect_of_isSubnormal {Q : Type*} [Group Q] [Finite Q] (hQ : CFSG.IsQuasisimple Q)
    {P : Subgroup Q} (hP : Group.IsPerfect P) (hsub : P.IsSubnormal) (hne : P ≠ ⊥) : P = ⊤ := by
  have hcomp : CFSG.IsComponent (⊤ : Subgroup Q) :=
    ⟨CFSG.LocalCores.isQuasisimple_of_mulEquiv Subgroup.topEquiv.symm hQ,
      Subgroup.IsSubnormal.top⟩
  rcases CFSG.LocalCores.component_subnormal_subgroup hcomp hsub with h | h
  · exact top_le_iff.mp h
  · exfalso
    apply hne
    have hle : (⊤ : Subgroup Q) ≤ Subgroup.centralizer (P : Set Q) :=
      Subgroup.commutator_eq_bot_iff_le_centralizer.mp h
    have hab : ∀ a b : P, a * b = b * a := fun a b =>
      Subtype.ext ((Subgroup.mem_centralizer_iff.mp (hle (Subgroup.mem_top (b : Q))) a a.2))
    have : Nontrivial P := (Subgroup.nontrivial_iff_ne_bot P).mpr hne
    have := hP
    exact (Group.IsPerfect.not_isSolvable P (Group.isSolvable_of_comm hab)).elim

end CFSG.RankThree.PartTwo.Sec15.Liebeck155R1T150.Pump

namespace CFSG.OddStandard.SmallF3.Omega

public theorem ff_layer_map {A B : Type} [Group A] [Group B] (f : A ≃* B) :
    (CFSG.layer A).map f.toMonoidHom = CFSG.layer B := by
  apply le_antisymm
  · rw [Subgroup.map_le_iff_le_comap]
    refine sSup_le fun K hK => ?_
    rw [← Subgroup.map_le_iff_le_comap]
    exact le_sSup (CFSG.LocalCores.isComponent_map_mulEquiv f hK)
  · refine sSup_le fun L hL => ?_
    have hL' : CFSG.IsComponent (L.map f.symm.toMonoidHom) :=
      CFSG.LocalCores.isComponent_map_mulEquiv f.symm hL
    have hle : L.map f.symm.toMonoidHom ≤ CFSG.layer A := le_sSup hL'
    have := Subgroup.map_mono (f := f.toMonoidHom) hle
    rwa [Subgroup.map_map, show f.toMonoidHom.comp f.symm.toMonoidHom = MonoidHom.id B from by
      ext; simp, Subgroup.map_id] at this

end CFSG.OddStandard.SmallF3.Omega

namespace CFSG.OddStandard.SmallF3.Omega
open Subgroup

public theorem subnormal_le_center_or_eq_top_of_isQuasisimple' {Q : Type*} [Group Q]
    (hQ : CFSG.IsQuasisimple Q) {N : Subgroup Q} (hN : N.IsSubnormal) :
    N ≤ center Q ∨ N = ⊤ := by
  rcases hN.lt_normal with htop | ⟨K, hKn, hNK, hKlt⟩
  · exact Or.inr htop
  · rcases CFSG.LocalCores.quasisimple_normal_subgroups hQ hKn with hKtop | hKc
    · exact absurd hKtop hKlt.ne
    · exact Or.inl (hNK.trans hKc)

end CFSG.OddStandard.SmallF3.Omega

namespace CFSG.StandardType

public lemma ggK1Df_solvable_not_quasi {G : Type*} [Group G] {S : Subgroup G}
    (h : Group.IsSolvable ↥S) : ¬ CFSG.IsQuasisimple ↥⁅S, S⁆ := by
  have := h
  intro hq
  have hle : ⁅S, S⁆ ≤ S := Subgroup.commutator_le_self S
  have : Group.IsSolvable ↥⁅S, S⁆ :=
    Group.isSolvable_of_isSolvable_injective (f := Subgroup.inclusion hle)
      (Subgroup.inclusion_injective hle)
  have : Group.IsPerfect ↥⁅S, S⁆ := hq.1
  have : Nontrivial ↥⁅S, S⁆ := CFSG.LocalCores.isQuasisimple_nontrivial hq
  exact Group.IsPerfect.not_isSolvable ↥⁅S, S⁆ inferInstance

end CFSG.StandardType

namespace CFSG.RankThree.PartTwo.Sec4.Item419Res3
open CFSG
open CFSG.LocalCores
variable {C : Type*} [Group C] [Finite C]

omit [Finite C] in
public theorem false_of_isComponent_le_of_isSolvable {K N : Subgroup C} (hK : IsComponent K)
    (hKN : K ≤ N) (hN : Group.IsSolvable N) : False := by
  have : Group.IsSolvable K :=
    Group.isSolvable_of_isSolvable_injective (Subgroup.inclusion_injective hKN)
  have : Nontrivial K := isQuasisimple_nontrivial hK.1
  have : Group.IsPerfect K := hK.1.1
  exact Group.IsPerfect.not_isSolvable K inferInstance

end CFSG.RankThree.PartTwo.Sec4.Item419Res3

namespace CFSG.SectionRank.QTK.CentreFact.LayerPair

public theorem _root_.CFSG.SectionRank.QTK.CentreFact.layer_commute_of_distinct_components {H : Type} [Group H] [Finite H] {L₁ L₂ : Subgroup H}
    (h₁ : CFSG.IsComponent L₁) (h₂ : CFSG.IsComponent L₂) (hne : L₁ ≠ L₂) :
    ∀ _a ∈ L₁, ∀ _b ∈ L₂, Commute _a _b := fun _a ha _b hb =>
  commutatorElement_eq_one_iff_commute.1 (Subgroup.mem_bot.1
    (((CFSG.LocalCores.distinct_components_commute h₁ h₂).resolve_left hne) ▸
      Subgroup.commutator_mem_commutator ha hb))

end CFSG.SectionRank.QTK.CentreFact.LayerPair

namespace CFSG.GH74.GLS.Stage2.Local.P27.QId

public theorem isQuasisimple_of_surjective_of_ker_eq {P A B : Type*} [Group P] [Group A] [Group B]
    (f : P →* A) (g : P →* B) (hf : Function.Surjective f) (hg : Function.Surjective g)
    (h : f.ker = g.ker) (hA : IsQuasisimple A) : IsQuasisimple B :=
  CFSG.LocalCores.isQuasisimple_of_mulEquiv
    ((QuotientGroup.quotientKerEquivOfSurjective f hf).symm.trans
      ((QuotientGroup.quotientMulEquivOfEq h).trans
        (QuotientGroup.quotientKerEquivOfSurjective g hg))) hA

end CFSG.GH74.GLS.Stage2.Local.P27.QId

namespace CFSG.EvenSporadicStandard.HSStd.Zassenhaus.PartA
open Subgroup
open CFSG
open CFSG.LocalCores
open scoped commutatorElement
variable {Γ : Type*} [Group Γ] [Finite Γ]

public theorem _root_.CFSG.GH74.GLS.IVK.Proofs2.Ivk94.le_centralizer_of_components' {A B : Subgroup Γ} (hA : IsComponent A) (hB : IsComponent B)
    (h : A ≠ B) : A ≤ Subgroup.centralizer (B : Set Γ) := by
  rcases distinct_components_commute hA hB with h' | h'
  · exact absurd h' h
  · exact Subgroup.commutator_eq_bot_iff_le_centralizer.mp h'

end CFSG.EvenSporadicStandard.HSStd.Zassenhaus.PartA

namespace CFSG.OddStandard.AltStdSec
open Subgroup
variable {X : Type} [Group X] [Finite X]

omit [Finite X] in
public theorem center_layer_le_fitting :
    (center (CFSG.layer X)).map (CFSG.layer X).subtype ≤ CFSG.fittingSubgroup X :=
  CFSG.WholeGroup.center_layer_le_fittingSubgroup

end CFSG.OddStandard.AltStdSec

namespace CFSG.RankThree.PartTwo.Sec21.FF79

public theorem s35_layer_normal {H : Type*} [Group H] : (layer H).Normal := by
  refine ⟨fun n hn g => ?_⟩
  have h := Semidihedral.PerfectLayerNormalization.isomorphism_maps_actual_layer (MulAut.conj g)
  rw [← h]
  exact Subgroup.mem_map.mpr ⟨n, hn, by simp [mul_assoc]⟩

end CFSG.RankThree.PartTwo.Sec21.FF79

namespace CFSG.RankThree.PartOne.S8

public theorem commutator_normalizes_component {Q : Type*} [Group Q] {U E : Subgroup Q}
    (hE : ∀ L : Subgroup Q, IsComponent L → E ≤ Subgroup.normalizer (L : Set Q))
    {L : Subgroup Q} (hL : IsComponent L) : ⁅U, E⁆ ≤ Subgroup.normalizer (L : Set Q) := by
  rw [Subgroup.commutator_le]
  intro u _ e he
  have h1 : u * e * u⁻¹ ∈ Subgroup.normalizer (L : Set Q) := by
    have h := hE _ (CFSG.LocalCores.isComponent_map_mulEquiv (MulAut.conj u⁻¹) hL) he
    rw [← Subgroup.map_equiv_normalizer_eq] at h
    obtain ⟨z, hz, hze⟩ := h
    have hzu : u * e * u⁻¹ = z := by
      rw [← hze]
      simp [mul_assoc]
    rw [hzu]
    exact hz
  rw [commutatorElement_def]
  exact mul_mem h1 (inv_mem (hE L hL he))

end CFSG.RankThree.PartOne.S8

namespace CFSG.GH74.Uniqueness.SU.K.R4
open Subgroup
open CFSG
open CFSG.LocalCores
variable {H : Type} [Group H] [Finite H]

public theorem layer_le_normalizer_component {K : Subgroup H} (hK : IsComponent K) :
    layer H ≤ normalizer (K : Set H) := by
  refine sSup_le fun L hL => ?_
  rcases distinct_components_commute hK hL with h | h
  · rw [← h]
    exact Subgroup.le_normalizer
  · have hL' : L ≤ centralizer (K : Set H) := by
      rw [Subgroup.commutator_comm] at h
      exact Subgroup.commutator_eq_bot_iff_le_centralizer.mp h
    exact hL'.trans (Subgroup.centralizer_le_normalizer (K : Set H))

end CFSG.GH74.Uniqueness.SU.K.R4

namespace CFSG.GH74.GLS.Stage2.Bender.Thm2.L102
open Subgroup
open CFSG
open scoped commutatorElement
variable {A : Type} [Group A]

public theorem isComponent_map_subtype {W : Subgroup A} [W.Normal] {K : Subgroup ↥W} (hK : IsComponent K) :
    IsComponent (K.map W.subtype) :=
  ⟨CFSG.LocalCores.isQuasisimple_of_mulEquiv (K.equivMapOfInjective W.subtype W.subtype_injective) hK.1,
    hK.2.trans' (inferInstance : W.Normal).isSubnormal⟩

end CFSG.GH74.GLS.Stage2.Bender.Thm2.L102

namespace CFSG.ComponentClassification.GrSLit.HeKN
open CFSG
open Subgroup
open scoped commutatorElement
variable {X : Type} [Group X]

public theorem commute_of_components [Finite X] {D K K' : Subgroup X} (hKD : K ≤ D) (hK'D : K' ≤ D)
    (hK : IsComponent (K.subgroupOf D)) (hK' : IsComponent (K'.subgroupOf D)) (hne : K ≠ K') :
    ∀ x ∈ K, ∀ y ∈ K', x * y = y * x := by
  rcases LocalCores.distinct_components_commute hK hK' with h | h
  · exfalso
    apply hne
    have h1 := Subgroup.subgroupOf_inj.mp h
    rwa [inf_eq_left.mpr hKD, inf_eq_left.mpr hK'D] at h1
  · intro x hx y hy
    have h1 : ⁅(⟨x, hKD hx⟩ : ↥D), (⟨y, hK'D hy⟩ : ↥D)⁆ ∈ ⁅K.subgroupOf D, K'.subgroupOf D⁆ :=
      commutator_mem_commutator (mem_subgroupOf.mpr hx) (mem_subgroupOf.mpr hy)
    rw [h, mem_bot, commutatorElement_eq_one_iff_mul_comm] at h1
    exact congrArg Subtype.val h1

end CFSG.ComponentClassification.GrSLit.HeKN

namespace CFSG.OddStandard.AltStdSec
open Subgroup
variable {X : Type} [Group X] [Finite X]

public theorem eq_or_eq_of_isComponent_of_layer {K K' J : Subgroup X} (hK : CFSG.IsComponent K)
    (hK' : CFSG.IsComponent K') (hlay : CFSG.layer X = K ⊔ K') (hJ : CFSG.IsComponent J) :
    J = K ∨ J = K' := by
  by_contra hne
  push Not at hne
  obtain ⟨hJK, hJK'⟩ := hne
  have h1 : ⁅J, K⁆ = ⊥ := (CFSG.LocalCores.distinct_components_commute hJ hK).resolve_left hJK
  have h2 : ⁅J, K'⁆ = ⊥ := (CFSG.LocalCores.distinct_components_commute hJ hK').resolve_left hJK'
  have hc : K ⊔ K' ≤ centralizer (J : Set X) := by
    refine sup_le ?_ ?_
    · rw [← Subgroup.le_centralizer_iff]
      exact Subgroup.commutator_eq_bot_iff_le_centralizer.1 h1
    · rw [← Subgroup.le_centralizer_iff]
      exact Subgroup.commutator_eq_bot_iff_le_centralizer.1 h2
  obtain ⟨a, ha, b, hb, hab⟩ := exists_not_comm_of_isComponent hJ
  have hbl : b ∈ K ⊔ K' := hlay ▸ le_layer_of_isComponent hJ hb
  exact hab (mem_centralizer_iff.1 (hc hbl) a ha)

end CFSG.OddStandard.AltStdSec

namespace CFSG.ComponentClassification.UnbalancedLayer
open CFSG
open CFSG.LocalCores
open Subgroup
open scoped commutatorElement Pointwise
variable {H : Type*} [Group H]

public theorem isComponent_conjugate {K : Subgroup H} (hK : IsComponent K) (g : H) :
    IsComponent (conjugate K g) := by
  unfold conjugate
  exact isComponent_map_mulEquiv _ hK

end CFSG.ComponentClassification.UnbalancedLayer

namespace CFSG.GH74.Generic.BProg.B2.WeakSigCaseB
open CFSG
open Subgroup
variable {Y : Type} [Group Y]

public theorem _root_.CFSG.RankThree.PartTwo.Sec14.Res2LBal.mem_centralizer_of_mem_of_ne [Finite Y] {L L' : Subgroup Y} (hL : IsComponent L)
    (hL' : IsComponent L') (hne : L ≠ L') {v : Y} (hv : v ∈ L') : v ∈ centralizer (L : Set Y) := by
  rw [mem_centralizer_iff]
  intro y hy
  exact RankThree.GF2n.Stroth80.comm_of_ne_component hL hL' hne y hy v hv

end CFSG.GH74.Generic.BProg.B2.WeakSigCaseB

namespace CFSG.ComponentClassification.Sol78
open CFSG
open Subgroup

public theorem layer_eq_top_of_mulEquiv {A B : Type*} [Group A] [Group B] (f : A ≃* B)
    (h : layer A = ⊤) : layer B = ⊤ := by
  have hle : (layer A).map f.toMonoidHom ≤ layer B := by
    rw [map_le_iff_le_comap]
    refine sSup_le fun K hK => ?_
    rw [← map_le_iff_le_comap]
    exact le_sSup (LocalCores.isComponent_map_mulEquiv f hK)
  rw [h, map_top_of_surjective _ f.surjective] at hle
  exact top_unique hle

end CFSG.ComponentClassification.Sol78

namespace CFSG.ComponentClassification.Sol76
open CFSG
open Subgroup
open CFSG.LocalCores
open scoped commutatorElement
variable {W : Type*} [Group W] [Finite W]

public theorem _root_.CFSG.RankThree.PartTwo.Sec16.Comp167.commute_of_isComponent {K L : Subgroup W} (hK : IsComponent K) (hL : IsComponent L) (hne : K ≠ L)
    {a b : W} (ha : a ∈ K) (hb : b ∈ L) : Commute a b := by
  rcases distinct_components_commute hK hL with h | h
  · exact absurd h hne
  · exact ((mem_centralizer_iff.mp (commutator_eq_bot_iff_le_centralizer.mp h ha)) b hb).symm

end CFSG.ComponentClassification.Sol76

namespace CFSG.HardMathSupport.Dickson.ElementCaseBp

public theorem layer_le_sup_centralizer {G : Type*} [Group G] [Finite G] {K : Subgroup G}
    (hK : CFSG.IsComponent K) : CFSG.layer G ≤ K ⊔ Subgroup.centralizer (K : Set G) := by
  rw [CFSG.layer.eq_sSup]
  refine sSup_le fun K' hK' => ?_
  by_cases h : K' = K
  · rw [h]
    exact le_sup_left
  · refine le_sup_of_le_right ?_
    rcases CFSG.LocalCores.distinct_components_commute (hK' : CFSG.IsComponent K') hK with h' | h'
    · exact absurd h' h
    · exact Subgroup.commutator_eq_bot_iff_le_centralizer.mp h'

end CFSG.HardMathSupport.Dickson.ElementCaseBp

namespace CFSG.RankThree.PartTwo.Sec14.Res2LBal
open CFSG
variable {X : Type} [Group X]

public theorem _root_.CFSG.ComponentClassification.GSThmB.HConfig.commute_of_isComponent [Finite X] {K L : Subgroup X} (hK : IsComponent K) (hL : IsComponent L)
    (hKL : K ≠ L)
    {x y : X} (hx : x ∈ K) (hy : y ∈ L) : Commute x y := by
  rcases CFSG.LocalCores.distinct_components_commute hK hL with h | h
  · exact absurd h hKL
  · have := Subgroup.commutator_eq_bot_iff_le_centralizer.mp h hx
    exact (Subgroup.mem_centralizer_iff.mp this y hy).symm

end CFSG.RankThree.PartTwo.Sec14.Res2LBal
