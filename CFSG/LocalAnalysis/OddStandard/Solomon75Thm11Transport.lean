module

public import CFSG.LocalAnalysis.ComponentClassification.CatalogueBPrimeJoinConvention
public import CFSG.LocalAnalysis.ComponentInitial.LocalComponents
public import CFSG.GH74.GLS.Basic

public section

namespace CFSG.OddStandard.Solomon75

open Subgroup CFSG CFSG.GH74.GLS CFSG.ComponentClassification.CatalogueBPrimeJoin

@[expose] def IsTwoGenQuasi (Q : Type*) [Group Q] : Prop :=
  primeResidual 2 Q = ⊤ ∧ IsQuasisimple (Q ⧸ pPrimeCore 2 Q)

theorem IsTwoGenQuasi.congr {Q Q' : Type*} [Group Q] [Group Q'] (e : Q ≃* Q')
    (h : IsTwoGenQuasi Q) : IsTwoGenQuasi Q' := by
  refine ⟨?_, ?_⟩
  · rw [← primeResidual_map_equiv 2 e, h.1]
    exact Subgroup.map_equiv_top e
  · obtain ⟨f⟩ := Stage2.Local.Prop28.quot_pPrimeCore_congr e
    exact (LocalAnalysis.ComponentInitial.isQuasisimple_congr f).1 h.2

theorem isTwoGenQuasi_congr_iff {Q Q' : Type*} [Group Q] [Group Q'] (e : Q ≃* Q') :
    IsTwoGenQuasi Q ↔ IsTwoGenQuasi Q' :=
  ⟨IsTwoGenQuasi.congr e, IsTwoGenQuasi.congr e.symm⟩

theorem isPComponent_two_iff {X : Type*} [Group X] [Finite X] {L : Subgroup X} :
    IsPComponent 2 L ↔ L.IsSubnormal ∧ IsTwoGenQuasi ↥L := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [pComponent_iff_subnormal_generated_quasisimple 2 L]
  exact ⟨fun ⟨a, b, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨a, b, c⟩⟩

theorem isTwoGenQuasi_subgroupOf_iff {X : Type*} [Group X] {A D : Subgroup X} (hAD : A ≤ D) :
    IsTwoGenQuasi ↥(A.subgroupOf D) ↔ IsTwoGenQuasi ↥A :=
  isTwoGenQuasi_congr_iff (Subgroup.subgroupOfEquivOfLe hAD)

theorem isPComponent_subgroupOf_mono {X : Type*} [Group X] [Finite X] {A D D' : Subgroup X}
    (hAD' : A ≤ D') (hD'D : D' ≤ D) (h : IsPComponent 2 (A.subgroupOf D)) :
    IsPComponent 2 (A.subgroupOf D') := by
  have hAD : A ≤ D := hAD'.trans hD'D
  rw [isPComponent_two_iff] at h ⊢
  refine ⟨?_, (isTwoGenQuasi_subgroupOf_iff hAD').2 ((isTwoGenQuasi_subgroupOf_iff hAD).1 h.2)⟩
  have := h.1.comap (Subgroup.inclusion hD'D)
  rwa [Subgroup.comap_inclusion_subgroupOf] at this

theorem isPComponent_subgroupOf_of_le {X : Type*} [Group X] [Finite X] {A D : Subgroup X}
    (hAD : A ≤ D) (h : IsPComponent 2 A) : IsPComponent 2 (A.subgroupOf D) := by
  rw [isPComponent_two_iff] at h ⊢
  exact ⟨h.1.subgroupOf, (isTwoGenQuasi_subgroupOf_iff hAD).2 h.2⟩

theorem isPComponent_subgroupOf_map_iff {G G' : Type*} [Group G] [Group G'] (p : ℕ)
    (f : G →* G') (hf : Function.Injective f) {A D : Subgroup G} (hAD : A ≤ D) :
    IsPComponent p ((A.map f).subgroupOf (D.map f)) ↔ IsPComponent p (A.subgroupOf D) := by
  let ψ : D ≃* D.map f := D.equivMapOfInjective f hf
  have key : (A.subgroupOf D).map ψ.toMonoidHom = (A.map f).subgroupOf (D.map f) := by
    ext ⟨x, hx⟩
    rw [mem_subgroupOf, mem_map]
    constructor
    · rintro ⟨⟨c, hc⟩, hcA, hceq⟩
      exact ⟨c, hcA, congrArg Subtype.val hceq⟩
    · rintro ⟨m, hm, rfl⟩
      exact ⟨⟨m, hAD hm⟩, hm, rfl⟩
  rw [← key]
  constructor
  · intro h
    have h2 := LocalAnalysis.ComponentInitial.isPComponent_map_of_isPComponent p ψ.symm h
    rwa [Subgroup.map_map, show ψ.symm.toMonoidHom.comp ψ.toMonoidHom = MonoidHom.id _ from by
      ext x; simp, Subgroup.map_id] at h2
  · exact LocalAnalysis.ComponentInitial.isPComponent_map_of_isPComponent p ψ

theorem isPComponent_subgroupOf_subgroupOf_iff {X : Type*} [Group X] {A D H : Subgroup X}
    (hAD : A ≤ D) (hAH : A ≤ H) :
    IsPComponent 2 ((A.subgroupOf H).subgroupOf (D.subgroupOf H)) ↔
      IsPComponent 2 (A.subgroupOf (D ⊓ H)) := by
  have h1 : (A.subgroupOf H) ≤ D.subgroupOf H := Subgroup.subgroupOf_mono H hAD
  have h := isPComponent_subgroupOf_map_iff 2 H.subtype H.subtype_injective h1
  rw [Subgroup.map_subgroupOf_eq_of_le hAH, Subgroup.subgroupOf_map_subtype] at h
  exact h.symm

end CFSG.OddStandard.Solomon75

end

namespace CFSG.OddStandard.Solomon75
open Subgroup
open CFSG
open CFSG.GH74.GLS
open scoped commutatorElement
variable {X : Type} [Group X] [Finite X]

public theorem bc_isTwoGenQuasi {H L : Subgroup X} (hL : IsPCompIn 2 H L) :
    IsTwoGenQuasi ↥L :=
  (isTwoGenQuasi_subgroupOf_iff hL.1).1 (isPComponent_two_iff.1 hL.2).2

end CFSG.OddStandard.Solomon75

namespace CFSG.OddStandard.Solomon75
open Subgroup
open CFSG
open CFSG.ComponentClassification.CatalogueBPrimeJoin
open scoped commutatorElement
variable {X : Type} [Group X] [Finite X]

public theorem ctl_exists_involution {L : Subgroup X} (hq : IsTwoGenQuasi ↥L) :
    ∃ v ∈ L, orderOf v = 2 := by
  have hfact : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hnt : Nontrivial ↥L := by
    by_contra hnot
    rw [not_nontrivial_iff_subsingleton] at hnot
    obtain ⟨a, b, hab⟩ := hq.2.2.2
    have h1 : Subsingleton (↑L ⧸ pPrimeCore 2 ↑L) := Quotient.instSubsingletonQuotient _
    have h2 : Subsingleton ((↑L ⧸ pPrimeCore 2 ↑L) ⧸ center (↑L ⧸ pPrimeCore 2 ↑L)) :=
      Quotient.instSubsingletonQuotient _
    exact hab (Subsingleton.elim (a * b) (b * a))
  have hdvd : 2 ∣ Nat.card ↥L := by
    by_contra hnd
    have hcop : Nat.Coprime 2 (Nat.card ↥L) :=
      (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 hnd
    have h1 := primeResidual_eq_bot_of_coprime_card (G := ↥L) 2 hcop
    rw [hq.1] at h1
    exact top_ne_bot h1
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' 2 hdvd
  exact ⟨x, x.2, by rw [Subgroup.orderOf_coe]; exact hx⟩

end CFSG.OddStandard.Solomon75
