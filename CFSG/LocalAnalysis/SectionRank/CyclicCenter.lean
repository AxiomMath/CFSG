module

public import CFSG.LocalAnalysis.SectionRank.SQT
public import CFSG.LocalAnalysis.ShultStronglyClosedTI.CentralSylowTransfer
public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.BGsection4.lemma_4_5_a
import CFSG.GroupTheory.ElementaryAbelianTransport
public import CFSG.LocalAnalysis.SectionRank.PRank
import CFSG.Shared.GroupTheory.ElementaryAbelianTransport_2

public section

namespace CFSG.SectionRank

open CFSG.Open

variable {L : Type*} [Group L] [Finite L] {p : ℕ} [hp : Fact p.Prime]

theorem exists_elemAbelian_sq_of_dvd_card_center [Group.IsPerfect L] (hp2 : p ≠ 2)
    (hZ : p ∣ Nat.card (Subgroup.center L)) :
    ∃ E : Subgroup L, IsElemAbelian p E ∧ Nat.card E = p ^ 2 := by
  obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' (G := Subgroup.center L) p hZ
  set A : Subgroup L := Subgroup.zpowers (a : L) with hAdef
  have hAZ : A ≤ Subgroup.center L := Subgroup.zpowers_le.2 a.2
  have hAo : orderOf (a : L) = p := by rw [Subgroup.orderOf_coe, ha]
  have hAp : IsPGroup p A := IsPGroup.of_card (by rw [Nat.card_zpowers, hAo, pow_one])
  obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow p L))
  have hAP := CFSG.ShultStronglyClosedTI.central_pSubgroup_le_sylow_derived P A hAZ hAp
  have hncyc : ¬ IsCyclic (P : Subgroup L) := by
    intro hcyc
    have : IsMulCommutative (P : Subgroup L) := ⟨⟨fun x y => by
      obtain ⟨g, hg⟩ := hcyc.exists_generator
      obtain ⟨i, rfl⟩ := hg x
      obtain ⟨j, rfl⟩ := hg y
      exact (Commute.zpow_zpow_self g i j).eq⟩⟩
    have hbot : commutator (P : Subgroup L) = ⊥ := commutator_eq_bot (P : Subgroup L)
    have ha' : (a : L) ∈ (commutator (P : Subgroup L)).map (P : Subgroup L).subtype :=
      hAP (Subgroup.mem_zpowers _)
    rw [hbot, Subgroup.map_bot, Subgroup.mem_bot] at ha'
    rw [ha', orderOf_one] at hAo
    exact hp.out.one_lt.ne hAo
  have : Fact (IsPGroup p (P : Subgroup L)) := ⟨P.isPGroup⟩
  obtain ⟨S, -, hScard, hSe⟩ := CFSG.lemma_4_5_a (R := (P : Subgroup L)) hp2 hncyc
  refine ⟨S.map (P : Subgroup L).subtype, isElemAbelian_map ?_ _, ?_⟩
  · exact (isElementaryAbelian_iff_isElemAbelian p S).1 hSe
  · rw [Subgroup.card_map_of_injective (P : Subgroup L).subtype_injective, hScard]

theorem perfect_cyclic_center_odd_elements [Group.IsPerfect L] (hp2 : p ≠ 2)
    (hpL : p ∣ Nat.card L) :
    (CFSG.pRank p (Subgroup.center L) ≤ 1 →
        ∃ g : L, orderOf g = p ∧ g ∉ Subgroup.center L) ∧
      (p ∣ Nat.card (Subgroup.center L) → 2 ≤ CFSG.pRank p L) := by
  refine ⟨fun hZ => ?_, fun hZ => ?_⟩
  · by_cases hpZ : p ∣ Nat.card (Subgroup.center L)
    · obtain ⟨E, hE, hcard⟩ := exists_elemAbelian_sq_of_dvd_card_center hp2 hpZ
      by_contra hall
      push Not at hall
      have hEZ : E ≤ Subgroup.center L := by
        intro g hg
        by_cases hg1 : g = 1
        · rw [hg1]; exact one_mem _
        · have hgo : orderOf g = p :=
            (hp.out.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one (hE.2 g hg))).resolve_left
              (fun h => hg1 (orderOf_eq_one_iff.1 h))
          exact hall g hgo
      have hE' : IsElemAbelian p (E.subgroupOf (Subgroup.center L)) :=
        HardMathSupport.Timmesfeld.Tables.T1b.isElemAbelian_subgroupOf hE _
      have hcard' : Nat.card (E.subgroupOf (Subgroup.center L)) = p ^ 2 := by
        rw [← hcard]
        exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe hEZ).toEquiv
      have h3 : 2 ≤ CFSG.pRank p (Subgroup.center L) := by
        rw [pRank_eq_open_pRank_top]
        exact le_pRank hp.out.one_lt le_top hE' hcard'
      omega
    · obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' (G := L) p hpL
      refine ⟨g, hg, fun hgZ => hpZ ?_⟩
      have := Subgroup.orderOf_dvd_natCard (Subgroup.center L) hgZ
      rwa [hg] at this
  · obtain ⟨E, hE, hcard⟩ := exists_elemAbelian_sq_of_dvd_card_center hp2 hZ
    rw [pRank_eq_open_pRank_top]
    exact le_pRank hp.out.one_lt le_top hE hcard

end CFSG.SectionRank

end

namespace CFSG.LocalAnalysis.UniquenessCase.UCK.N588T
open Subgroup
variable {X : Type} [Group X] [Finite X]

public theorem _root_.CFSG.LocalAnalysis.AGL81TheoremCD.Section12.two_le_pRank_three_of_not_isCyclic {T : Subgroup X} (hT : IsPGroup 3 T) (hnc : ¬ IsCyclic T) :
    2 ≤ CFSG.Open.pRank 3 T := by
  have : Fact (IsPGroup 3 T) := ⟨hT⟩
  obtain ⟨E, -, hEcard, hEel⟩ := CFSG.lemma_4_5_a (p := 3) (by norm_num) hnc
  have := hEel
  refine CFSG.SectionRank.le_pRank (by norm_num) (Subgroup.map_subtype_le E)
    ((CFSG.SectionRank.isElementaryAbelian_iff_isElemAbelian 3 _).mp
      CFSG.IsElementaryAbelian.map_subtype) ?_
  rw [Subgroup.card_map_of_injective T.subtype_injective, hEcard]

end CFSG.LocalAnalysis.UniquenessCase.UCK.N588T

namespace CFSG.LocalAnalysis.GLTheoremB.MovingAround.Lemma1315b
open CFSG.Open
variable {G : Type} [Group G]

public theorem _root_.CFSG.LocalAnalysis.GLTheoremA.S11.y10x_exists_E_sq [Finite G] {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {E : Subgroup G}
    (hE : IsPGroup p E) (hnc : ¬ IsCyclic E) :
    ∃ F : Subgroup G, F ≤ E ∧ IsElemAbelian p F ∧ Nat.card F = p ^ 2 := by
  have : Fact (IsPGroup p E) := ⟨hE⟩
  obtain ⟨S, -, hScard, hSel⟩ := CFSG.lemma_4_5_a hp2 hnc
  have := hSel
  have hSm : CFSG.IsElementaryAbelian p (S.map E.subtype) := CFSG.IsElementaryAbelian.map_subtype
  refine ⟨S.map E.subtype, Subgroup.map_subtype_le S,
    (CFSG.SectionRank.isElementaryAbelian_iff_isElemAbelian p _).mp hSm, ?_⟩
  rw [Subgroup.card_map_of_injective E.subtype_injective, hScard]

end CFSG.LocalAnalysis.GLTheoremB.MovingAround.Lemma1315b

namespace CFSG.QuasithinUnique.Vol2Native.L239

public theorem _root_.CFSG.Quasithin.H13.L128P.two_le_pRank_of_not_isCyclic' {P : Type} [Group P] [Finite P] {p : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) (hP : IsPGroup p P) (hnc : ¬ IsCyclic P) :
    2 ≤ CFSG.Open.pRank p (⊤ : Subgroup P) := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (IsPGroup p P) := ⟨hP⟩
  obtain ⟨S, -, hScard, hSel⟩ := CFSG.lemma_4_5_a hp2 hnc
  exact CFSG.SectionRank.le_pRank hp.one_lt le_top
    ((CFSG.SectionRank.isElementaryAbelian_iff_isElemAbelian p S).1 hSel) hScard

end CFSG.QuasithinUnique.Vol2Native.L239

namespace CFSG.Quasithin.B45Mat.M12
open Module

public theorem isIrreducible_of_finrank_eq_one {G k V : Type*} [Group G] [Field k] [AddCommGroup V]
    [Module k V] (ρ : Representation k G V) (h : finrank k V = 1) : ρ.IsIrreducible := by
  have hs : IsSimpleModule k V := isSimpleModule_iff_finrank_eq_one.2 h
  have hnt : Nontrivial V := Module.nontrivial_of_finrank_eq_succ h
  have hbt : (⊥ : Subrepresentation ρ) ≠ ⊤ := by
    intro hbt
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    have hvtop : v ∈ (⊤ : Subrepresentation ρ) := Submodule.mem_top
    rw [← hbt] at hvtop
    exact hv ((Submodule.mem_bot k).mp hvtop)
  have : Nontrivial (Subrepresentation ρ) := ⟨⟨⊥, ⊤, hbt⟩⟩
  refine ⟨fun U => ?_⟩
  rcases IsSimpleOrder.eq_bot_or_eq_top U.toSubmodule with h0 | h0
  · left
    ext v
    rw [h0]
    rfl
  · right
    ext v
    rw [h0]
    rfl

end CFSG.Quasithin.B45Mat.M12

namespace CFSG.Quasithin.H13.L34Br
open CFSG.Open
variable {Y : Type} [Group Y] {K : Subgroup Y}

public theorem isElemAbelian_subgroupOf' {p : ℕ} {E : Subgroup Y} (hE : IsElemAbelian p E) :
    IsElemAbelian p (E.subgroupOf K) := CFSG.Open.IsElemAbelian.subgroupOf hE K

end CFSG.Quasithin.H13.L34Br
