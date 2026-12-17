module

public import CFSG.Assembly.ComponentTypeDefs
public import CFSG.LocalAnalysis.OddStandard.SmallF3.Omega.Sec3Defs

public section

namespace CFSG.OddStandard.SmallF3.Omega

open Subgroup CFSG.Blueprint

variable {G : Type} [Group G]

@[expose] def IsSylow2Of (S H : Subgroup G) : Prop :=
  S ≤ H ∧ IsPGroup 2 S ∧ ¬ 2 ∣ S.relIndex H

@[expose] def IsMaxElemAbelianIn (S A : Subgroup G) : Prop :=
  A ≤ S ∧ CFSG.Open.IsElemAbelian 2 A ∧
    ∀ B : Subgroup G, B ≤ S → CFSG.Open.IsElemAbelian 2 B → Nat.card B ≤ Nat.card A

@[expose] def centerIn (L : Subgroup G) : Subgroup G :=
  (Subgroup.center L).map L.subtype

@[expose] noncomputable def ctrQ (X : Subgroup G) : ℕ :=
  Nat.card (X ⧸ center X)

@[expose] def conjClassIn (H : Subgroup G) (x : G) : Set G :=
  {y | ∃ h ∈ H, y = h * x * h⁻¹}

structure Asc82Notation {G : Type} [Group G] (t : G) (L : Subgroup G) (S : Subgroup G) (z : G) :
    Prop where
  sylow : IsSylow2Of S (centralizer ({t} : Set G))
  mem_S : z ∈ S
  central : ∀ s ∈ S, s * z = z * s
  pocket : IsI4PlusIn L z

theorem IsSylow2Of.exists_sylow {S H : Subgroup G} (h : IsSylow2Of S H) :
    ∃ P : Sylow 2 ↥H, (P : Subgroup ↥H).map H.subtype = S := by
  obtain ⟨hle, hp, hndvd⟩ := h
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hP0 : IsPGroup 2 ↥(S.subgroupOf H) :=
    hp.of_equiv (Subgroup.subgroupOfEquivOfLe hle).symm
  have hnd : ¬ 2 ∣ (S.subgroupOf H).index := hndvd
  refine ⟨hP0.toSylow hnd, ?_⟩
  rw [IsPGroup.toSylow_coe]
  exact Subgroup.map_subgroupOf_eq_of_le hle

theorem isSylow2Of_map_sylow [Finite G] {H : Subgroup G} (P : Sylow 2 ↥H) :
    IsSylow2Of ((P : Subgroup ↥H).map H.subtype) H := by
  refine ⟨Subgroup.map_subtype_le _, ?_, ?_⟩
  · exact (P.isPGroup).of_equiv (Subgroup.equivMapOfInjective _ H.subtype H.subtype_injective)
  · have h : ((P : Subgroup ↥H).map H.subtype).subgroupOf H = (P : Subgroup ↥H) :=
      Subgroup.comap_map_eq_self_of_injective H.subtype_injective _
    rw [Subgroup.relIndex, h]
    exact P.not_dvd_index

end CFSG.OddStandard.SmallF3.Omega

end

namespace CFSG.OddStandard.SmallF3.Omega
open Subgroup
variable {G : Type} [Group G]

public theorem _root_.CFSG.OddStandard.SmallF3.Omega.sec5_mem_centerIn_iff {X : Subgroup G} {x : G} :
    x ∈ centerIn X ↔ x ∈ X ∧ ∀ y ∈ X, x * y = y * x := by
  constructor
  · rintro ⟨c, hc, rfl⟩
    refine ⟨c.2, fun y hy => ?_⟩
    have := Subgroup.mem_center_iff.1 hc ⟨y, hy⟩
    exact congrArg Subtype.val this.symm
  · rintro ⟨hx, h⟩
    refine ⟨⟨x, hx⟩, Subgroup.mem_center_iff.2 fun g => Subtype.ext ?_, rfl⟩
    exact (h g g.2).symm

end CFSG.OddStandard.SmallF3.Omega

namespace CFSG.OddStandard.SmallF3.Omega

public theorem ff_isSylow2Of_normalizer {H : Type} [Group H] {P B : Subgroup H}
    (hP : IsSylow2Of P ⊤) (hNB : P ≤ Subgroup.normalizer (B : Set H)) :
    IsSylow2Of P (Subgroup.normalizer (B : Set H)) := by
  refine ⟨hNB, hP.2.1, ?_⟩
  intro hdvd
  apply hP.2.2
  have hrel := Subgroup.relIndex_mul_relIndex (H := P)
    (K := Subgroup.normalizer (B : Set H)) (L := ⊤) hNB le_top
  rw [← hrel]
  exact dvd_mul_of_dvd_left hdvd _

end CFSG.OddStandard.SmallF3.Omega

namespace CFSG.OddStandard.SmallF3.Omega

public theorem centerIn_commute {G : Type} [Group G] {H : Subgroup G} {a x : G}
    (ha : a ∈ centerIn H) (hx : x ∈ H) : a * x = x * a := by
  obtain ⟨a', ha', rfl⟩ := Subgroup.mem_map.mp ha
  exact (congrArg Subtype.val (Subgroup.mem_center_iff.mp ha' ⟨x, hx⟩)).symm

end CFSG.OddStandard.SmallF3.Omega

namespace CFSG.OddStandard.SmallF3.Omega
open Subgroup
variable {G : Type} [Group G]

public theorem sec4_t_mem_S [Finite G] {t : G} {S : Subgroup G}
    (hS : IsSylow2Of S (centralizer ({t} : Set G))) (ht : orderOf t = 2) : t ∈ S := by
  let H : Subgroup G := centralizer ({t} : Set G)
  have hS' : IsSylow2Of S H := hS
  have htH : t ∈ H := by
    rw [Subgroup.mem_centralizer_iff]
    intro y hy
    rw [Set.mem_singleton_iff] at hy
    subst hy
    rfl
  let t' : ↥H := ⟨t, htH⟩
  obtain ⟨P, hP⟩ := hS'.exists_sylow
  have ht'center : t' ∈ Subgroup.center ↥H := by
    rw [Subgroup.mem_center_iff]
    intro a
    apply Subtype.ext
    show (a : G) * t = t * (a : G)
    exact (Subgroup.mem_centralizer_iff.mp a.2 t (Set.mem_singleton t)).symm
  have hnorm : (Subgroup.zpowers t').Normal :=
    Subgroup.normal_of_le_center (Subgroup.zpowers_le.mpr ht'center)
  have ht'ord : orderOf t' = 2 := by
    change orderOf (⟨t, htH⟩ : ↥H) = 2
    rw [Subgroup.orderOf_mk t htH, ht]
  have hcard : Nat.card (Subgroup.zpowers t') = 2 := by
    rw [Nat.card_zpowers, ht'ord]
  have hp : IsPGroup 2 (Subgroup.zpowers t') :=
    IsPGroup.of_card (n := 1) (by rw [hcard]; norm_num)
  have ht'P : t' ∈ (P : Subgroup ↥H) := hp.le_sylow_of_normal P (Subgroup.mem_zpowers t')
  have htmap : t ∈ (P : Subgroup ↥H).map H.subtype := ⟨t', ht'P, rfl⟩
  rwa [hP] at htmap

end CFSG.OddStandard.SmallF3.Omega

namespace CFSG.OddStandard.SmallF3.Omega
open Subgroup
variable {G : Type} [Group G]

public theorem sec68_exists_sylow_ge [Finite G] {B H : Subgroup G} (hB : IsPGroup 2 B) (hBH : B ≤ H) :
    ∃ P : Subgroup G, IsSylow2Of P H ∧ B ≤ P := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hB' : IsPGroup 2 (B.subgroupOf H) :=
    hB.of_equiv (Subgroup.subgroupOfEquivOfLe hBH).symm
  obtain ⟨Q, hBQ⟩ := hB'.exists_le_sylow
  refine ⟨(Q : Subgroup ↥H).map H.subtype, isSylow2Of_map_sylow Q, ?_⟩
  intro b hb
  have hbQ : (⟨b, hBH hb⟩ : ↥H) ∈ (Q : Subgroup ↥H) :=
    hBQ (by rw [Subgroup.mem_subgroupOf]; exact hb)
  exact Subgroup.mem_map_of_mem H.subtype hbQ

end CFSG.OddStandard.SmallF3.Omega
