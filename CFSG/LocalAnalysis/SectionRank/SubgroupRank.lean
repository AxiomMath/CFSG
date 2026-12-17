module

public import CFSG.LocalAnalysis.SectionRank.PRank

public section

namespace CFSG.SectionRank

open Subgroup

variable {G : Type*} [Group G] [Finite G] {p : ℕ}

theorem pRank_eq_pRank_top_subgroup (H : Subgroup G) :
    Open.pRank p H = Open.pRank p (⊤ : Subgroup H) := by
  unfold Open.pRank
  congr 1
  ext k
  constructor
  · rintro ⟨E, hEH, hE, hk⟩
    have := hE.1
    refine ⟨E.subgroupOf H, le_top, ⟨⟨⟨fun a b => Subtype.ext (Subtype.ext ?_)⟩⟩,
      fun x hx => Subtype.ext (hE.2 _ hx)⟩, ?_⟩
    · change ((a : H) : G) * ((b : H) : G) = ((b : H) : G) * ((a : H) : G)
      exact congrArg Subtype.val (mul_comm' (⟨(a : H), a.2⟩ : E) ⟨(b : H), b.2⟩)
    · rw [← hk]
      exact Nat.card_congr (subgroupOfEquivOfLe hEH).toEquiv
  · rintro ⟨E, -, hE, hk⟩
    refine ⟨E.map H.subtype, map_subtype_le E, isElemAbelian_map hE _, ?_⟩
    rw [card_map_of_injective H.subtype_injective, hk]

theorem pRank_le_card_of_one_lt (hp : 1 < p) (H : Subgroup G) : Open.pRank p H ≤ Nat.card G := by
  obtain ⟨E, -, -, hE⟩ := exists_pRank hp H
  have h1 : Open.pRank p H < p ^ Open.pRank p H := Nat.lt_pow_self hp
  have h2 : Nat.card E ≤ Nat.card G := Subgroup.card_le_card_group E
  omega

end CFSG.SectionRank

end

namespace CFSG.Quasithin.RonanF617.Setting

public theorem twoLocalPrimeRank_le_evenRank {X : Type*} [Group X] [Finite X] {p : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) : CFSG.Open.twoLocalPrimeRank p X ≤ CFSG.Open.evenRank X := by
  refine csSup_le' ?_
  rintro _ ⟨H, hH, rfl⟩
  exact le_csSup ⟨Nat.card X, by
    rintro _ ⟨q, L, hq, -, -, rfl⟩
    exact CFSG.SectionRank.pRank_le_card_of_one_lt hq.one_lt L⟩ ⟨p, H, hp, hp2, hH, rfl⟩

end CFSG.Quasithin.RonanF617.Setting

namespace CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8

public theorem pRank_subgroupOf_eq_aux {G : Type} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    {K D : Subgroup G} (h : K ≤ D) :
    CFSG.Open.pRank p (K.subgroupOf D) = CFSG.Open.pRank p K := by
  rw [CFSG.SectionRank.pRank_eq_pRank_top_subgroup (K.subgroupOf D),
    CFSG.SectionRank.pRank_eq_pRank_top_subgroup K]
  exact CFSG.SectionRank.pRank_top_eq_of_mulEquiv
    (Fact.out : p.Prime).one_lt (Subgroup.subgroupOfEquivOfLe h)

end CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8

namespace CFSG.LocalAnalysis.RankThreeUC.AGL81C
open CFSG.Open
open Subgroup
variable {G : Type} [Group G] [Finite G]

public theorem _root_.CFSG.LocalAnalysis.UniquenessCase.UCK.twoLocalPrimeRank_subgroup_le' {p : ℕ} (hp : p.Prime) (H : Subgroup G) :
    twoLocalPrimeRank p H ≤ twoLocalPrimeRank p G := by
  refine csSup_le' ?_
  rintro _ ⟨L, ⟨P, hP1, hP2, rfl⟩, rfl⟩
  set L' : Subgroup G := normalizer ((P.map H.subtype : Subgroup G) : Set G) with hL'
  have hL'loc : IsTwoLocal L' := by
    refine ⟨P.map H.subtype, ?_,
      hP2.of_equiv (P.equivMapOfInjective H.subtype H.subtype_injective), rfl⟩
    intro h
    exact hP1 ((Subgroup.map_eq_bot_iff_of_injective P H.subtype_injective).mp h)
  have hle : (normalizer (P : Set H)).map H.subtype ≤ L' :=
    Subgroup.le_normalizer_map (H := P) H.subtype
  have h1 : CFSG.Open.pRank p (normalizer (P : Set H)) ≤ CFSG.Open.pRank p L' :=
    (CFSG.SectionRank.pRank_le_map hp.one_lt H.subtype H.subtype_injective _).trans
      (CFSG.SectionRank.pRank_mono hp.one_lt hle)
  refine h1.trans (le_csSup ⟨Nat.card G, ?_⟩ ⟨L', hL'loc, rfl⟩)
  rintro _ ⟨K, -, rfl⟩
  exact CFSG.SectionRank.pRank_le_card_of_one_lt hp.one_lt K

end CFSG.LocalAnalysis.RankThreeUC.AGL81C

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Open
open Subgroup
variable {X : Type} [CommGroup X] [Finite X]

public theorem s16nt_pRank_nt_top {L : Subgroup (MulAut X)}
    (hnt : ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ 2 ≤ CFSG.Open.pRank q L) :
    ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ 2 ≤ CFSG.Open.pRank q (⊤ : Subgroup ↥L) := by
  obtain ⟨q, hqp, hq2, hqr⟩ := hnt
  exact ⟨q, hqp, hq2, by
    rw [← CFSG.SectionRank.pRank_eq_pRank_top_subgroup L]
    exact hqr⟩

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.HardMathSupport.Solomon.Proving
open CFSG.Open
variable {M : Type*} [Group M] [Finite M] {p : ℕ}

public theorem pRank_le_card (hp : p.Prime) (H : Subgroup M) : CFSG.Open.pRank p H ≤ Nat.card M :=
  CFSG.SectionRank.pRank_le_card_of_one_lt hp.one_lt H

end CFSG.HardMathSupport.Solomon.Proving
