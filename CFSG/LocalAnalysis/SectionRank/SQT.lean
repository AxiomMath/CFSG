module

public import CFSG.Foundations.Basic
public import CFSG.LocalAnalysis.SectionRank.PRank

public section

namespace CFSG.SectionRank

theorem isElementaryAbelian_iff_isElemAbelian {G : Type*} [Group G] (p : ℕ) (E : Subgroup G) :
    IsElementaryAbelian p E ↔ CFSG.Open.IsElemAbelian p E := by
  constructor
  · intro h
    exact ⟨h.toIsMulCommutative, fun x hx => elemPow_eq_one_of_isElementaryAbelian x hx⟩
  · rintro ⟨hc, hp⟩
    exact { toIsMulCommutative := hc
            exponent_dvd_p := Monoid.exponent_dvd_of_forall_pow_eq_one fun x =>
              Subtype.ext (by rw [Subgroup.coe_pow, hp x x.2, Subgroup.coe_one]) }

theorem pRank_eq_open_pRank_top (p : ℕ) (H : Type*) [Group H] [Finite H] :
    CFSG.pRank p H = CFSG.Open.pRank p (⊤ : Subgroup H) := by
  unfold CFSG.pRank CFSG.Open.pRank
  congr 1
  ext r
  simp only [Set.mem_ofPred_eq, le_top, true_and, isElementaryAbelian_iff_isElemAbelian]

theorem isStronglyQuasithin_iff {H : Type*} [Group H] [Finite H] :
    IsStronglyQuasithin H ↔
      ∀ q : ℕ, q.Prime → q ≠ 2 → CFSG.Open.pRank q (⊤ : Subgroup H) ≤ 2 := by
  simp only [IsStronglyQuasithin, pRank_eq_open_pRank_top]

end CFSG.SectionRank

end

namespace CFSG.HardMathSupport.Solomon.Coordinator.LieSemisimple

end CFSG.HardMathSupport.Solomon.Coordinator.LieSemisimple

namespace CFSG.RankThree.OddKernel
open Subgroup
open CFSG.SectionRank
open scoped commutatorElement

public theorem _root_.CFSG.ComponentClassification.FooteLit.pRank_le_pRank_of_injective {p : ℕ} (hp : 1 < p) {G H : Type*} [Group G] [Group H]
    [Finite G] [Finite H] (f : G →* H) (hf : Function.Injective f) : pRank p G ≤ pRank p H := by
  rw [pRank_eq_open_pRank_top, pRank_eq_open_pRank_top]
  exact pRank_top_le_of_injective hp f hf

end CFSG.RankThree.OddKernel

namespace CFSG.Quasithin.Vol2.Ch11.SecD.O8H
open CFSG.Open
variable {G : Type} [Group G] [Finite G]

public theorem _root_.CFSG.LocalAnalysis.WeakClosure81.pRank_coe_mono {q : ℕ} (hq : 1 < q) {Y Z : Subgroup G} (h : Y ≤ Z) :
    CFSG.pRank q ↥Y ≤ CFSG.pRank q ↥Z := by
  rw [CFSG.SectionRank.pRank_eq_open_pRank_top, CFSG.SectionRank.pRank_eq_open_pRank_top]
  exact CFSG.SectionRank.pRank_top_le_of_injective hq (Subgroup.inclusion h)
    (Subgroup.inclusion_injective h)

end CFSG.Quasithin.Vol2.Ch11.SecD.O8H

namespace CFSG.QuasithinUnique.Setup.X1
open CFSG.SectionRank

public theorem isSQT_of_injective {G G' : Type} [Group G] [Group G'] [Finite G'] (f : G →* G')
    (hf : Function.Injective f) (h : CFSG.IsStronglyQuasithin G') : CFSG.IsStronglyQuasithin G := by
  have : Finite G := Finite.of_injective f hf
  rw [isStronglyQuasithin_iff] at h ⊢
  intro q hq hq2
  exact (pRank_top_le_of_injective hq.one_lt f hf).trans (h q hq hq2)

end CFSG.QuasithinUnique.Setup.X1

namespace CFSG.LocalAnalysis.GLTheoremB.MovingAround.Lemma1210

end CFSG.LocalAnalysis.GLTheoremB.MovingAround.Lemma1210

namespace CFSG.GH74.GLS.Stage2.Signalizer.Ivk8

end CFSG.GH74.GLS.Stage2.Signalizer.Ivk8

namespace CFSG.HardMathSupport.Solomon.UniquenessMaximal
open CFSG.Open
variable {G : Type} [Group G] [Finite G]

public theorem open_pRank_le_pRank {p : ℕ} (hp : 1 < p) (H : Subgroup G) :
    Open.pRank p H ≤ CFSG.pRank p ↥H := by
  obtain ⟨E, hEH, hE, hcard⟩ := CFSG.SectionRank.exists_pRank hp H
  rw [CFSG.SectionRank.pRank_eq_open_pRank_top]
  refine CFSG.SectionRank.le_pRank_of_injective hp (fun a b => ?_) (fun a => ?_) hcard
    (Subgroup.inclusion hEH) (Subgroup.inclusion_injective hEH) le_top
  · exact Subtype.ext (by simpa using congrArg Subtype.val (hE.1.is_comm.comm a b))
  · exact Subtype.ext (by simpa using hE.2 a a.2)

end CFSG.HardMathSupport.Solomon.UniquenessMaximal

namespace CFSG.HardMathSupport.Solomon.UniquenessMaximal
open CFSG.Open
variable {G : Type} [Group G] [Finite G]

public theorem pRank_le_open_pRank {p : ℕ} (hp : 1 < p) (E : Subgroup G) :
    CFSG.pRank p ↥E ≤ Open.pRank p E := by
  rw [CFSG.SectionRank.pRank_eq_open_pRank_top]
  refine (CFSG.SectionRank.pRank_le_map hp E.subtype E.subtype_injective ⊤).trans ?_
  rw [Subgroup.map_top, Subgroup.range_subtype]

end CFSG.HardMathSupport.Solomon.UniquenessMaximal

namespace CFSG.GH74.GLS
open Subgroup
variable {G : Type} [Group G] [Finite G]

public theorem le_pRank_group_of_elem {B : Subgroup G} (hB : CFSG.IsElementaryAbelian 2 ↥B)
    {k : ℕ} (hk : Nat.card ↥B = 2 ^ k) : k ≤ pRank 2 G := by
  have := hB
  rw [CFSG.SectionRank.pRank_eq_open_pRank_top]
  exact CFSG.SectionRank.le_pRank one_lt_two le_top
    ⟨inferInstance, fun x hx => CFSG.elemPow_eq_one_of_isElementaryAbelian x hx⟩ hk

end CFSG.GH74.GLS

namespace CFSG.HardMathSupport.Meierfrankenfeld.AGL81

public theorem _root_.CFSG.HardMathSupport.Meierfrankenfeld.AGL81.FF531.isCatalogGroup_centerQuotient' {X : Type*} [Group X]
    (hX : CFSG.Open.IsKGroup X) {K : Subgroup X} (hK : CFSG.IsQuasisimple ↥K) :
    CFSG.Open.IsCatalogGroup (↥K ⧸ Subgroup.center ↥K) := by
  have heq : ((Subgroup.center ↥K).map K.subtype).subgroupOf K = Subgroup.center ↥K :=
    Subgroup.comap_map_eq_self_of_injective K.subtype_injective _
  have hle : (Subgroup.center ↥K).map K.subtype ≤ K := Subgroup.map_subtype_le _
  have hnorm : (((Subgroup.center ↥K).map K.subtype).subgroupOf K).Normal := by
    rw [heq]; infer_instance
  let e0 : ↥K ⧸ ((Subgroup.center ↥K).map K.subtype).subgroupOf K ≃* ↥K ⧸ Subgroup.center ↥K :=
    QuotientGroup.quotientMulEquivOfEq heq
  have hsimple : IsSimpleGroup (↥K ⧸ ((Subgroup.center ↥K).map K.subtype).subgroupOf K) :=
    haveI := hK.2.1
    e0.isSimpleGroup
  have hnab : ∃ a b : ↥K ⧸ ((Subgroup.center ↥K).map K.subtype).subgroupOf K, a * b ≠ b * a := by
    obtain ⟨a, b, hab⟩ := hK.2.2
    exact ⟨e0.symm a, e0.symm b, fun h => hab (by simpa using congrArg e0 h)⟩
  obtain ⟨i, ⟨e⟩⟩ := hX K ((Subgroup.center ↥K).map K.subtype) hle hsimple hnab
  exact ⟨i, ⟨e0.symm.trans e⟩⟩

end CFSG.HardMathSupport.Meierfrankenfeld.AGL81

namespace CFSG.LocalAnalysis.RankThreeTheoremC.Hyp111

end CFSG.LocalAnalysis.RankThreeTheoremC.Hyp111

namespace CFSG.ComponentClassification.UnbalancedCorr

public theorem pRank_two_quotient_pPrimeCore (X : Type*) [Group X] [Finite X] :
    pRank 2 X = pRank 2 (X ⧸ pPrimeCore 2 X) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [SectionRank.pRank_eq_open_pRank_top, SectionRank.pRank_eq_open_pRank_top,
    SectionRank.pRank_quotient_eq (pPrimeCore 2 X)
      ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mp pPrimeCore_coprime_card)]

end CFSG.ComponentClassification.UnbalancedCorr

namespace CFSG.CGT.PushingUpLit.CGT6M
open CFSG
open CFSG.Open
open scoped commutatorElement

end CFSG.CGT.PushingUpLit.CGT6M

namespace CFSG.ASVolI

public theorem burnside_pRank_quotient_two {Y : Type*} [Group Y] [Finite Y] (N : Subgroup Y)
    [N.Normal]
    (hN : IsPGroup 2 N) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    CFSG.pRank p (Y ⧸ N) = CFSG.pRank p Y := by
  have : Fact p.Prime := ⟨hp⟩
  have hnd : ¬ p ∣ Nat.card N := by
    intro h
    obtain ⟨k, hk⟩ := (IsPGroup.iff_card (p := 2)).1 hN
    rw [hk] at h
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow h))
  have h := CFSG.SectionRank.pRank_quotient_eq (p := p) N hnd
  rw [CFSG.SectionRank.pRank_eq_open_pRank_top p (Y ⧸ N),
    CFSG.SectionRank.pRank_eq_open_pRank_top p Y]
  exact h

end CFSG.ASVolI

namespace CFSG.LocalAnalysis.RankThreeTheoremC
open CFSG.Open
open Subgroup
variable {X : Type} [Group X] [Finite X]

omit [Finite X] in
public lemma isElemAbelian_zpowers_of_orderOf_aux {x : X} (hx : orderOf x = 3) :
    CFSG.Open.IsElemAbelian 3 (zpowers x) ∧ Nat.card (zpowers x) = 3 ^ 1 := by
  refine ⟨(CFSG.SectionRank.isElementaryAbelian_iff_isElemAbelian 3 _).1 ?_, ?_⟩
  · exact CFSG.IsElementaryAbelian.zpowers_of_pow_eq_one (hx ▸ pow_orderOf_eq_one x)
  · rw [Nat.card_zpowers, hx, pow_one]

end CFSG.LocalAnalysis.RankThreeTheoremC

namespace CFSG.Quasithin.H13.VolI
open Subgroup
open scoped commutatorElement

public theorem _root_.CFSG.Quasithin.C126.A5.isQuasisimple_of_alt_five {Q : Type*} [Group Q]
    (e : Q ≃* alternatingGroup (Fin 5)) : CFSG.IsQuasisimple Q := by
  have : IsSimpleGroup (alternatingGroup (Fin 5)) := alternatingGroup.isSimpleGroup (by simp)
  have hsimp : IsSimpleGroup Q := e.isSimpleGroup
  obtain ⟨a, b, hab⟩ : ∃ a b : Q, a * b ≠ b * a := by
    obtain ⟨a', b', h⟩ : ∃ a b : alternatingGroup (Fin 5), a * b ≠ b * a := by decide
    refine ⟨e.symm a', e.symm b', fun h' => h ?_⟩
    have := congrArg e h'
    simpa using this
  have hcenter : center Q = ⊥ := by
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (center Q) with h | h
    · exact h
    · exfalso
      apply hab
      have hc : a ∈ center Q := h ▸ mem_top a
      exact (mem_center_iff.mp hc b).symm
  let e' : Q ⧸ center Q ≃* Q :=
    (QuotientGroup.quotientMulEquivOfEq hcenter).trans QuotientGroup.quotientBot
  refine ⟨⟨?_⟩, e'.isSimpleGroup, e'.symm a, e'.symm b, fun h => hab ?_⟩
  · rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (commutator Q) with h | h
    · exfalso
      apply hab
      have hc : ⁅a, b⁆ ∈ commutator Q := commutator_mem_commutator (mem_top a) (mem_top b)
      rw [h, mem_bot, commutatorElement_eq_one_iff_mul_comm] at hc
      exact hc
    · exact h
  · have := congrArg e' h
    simpa using this

end CFSG.Quasithin.H13.VolI

namespace CFSG.RankThree.PartOne.Quotient36

public theorem pRank_mono_subgroup {G : Type*} [Group G] [Finite G] {q : ℕ} (hq : 1 < q)
    {Y Z : Subgroup G} (h : Y ≤ Z) : CFSG.pRank q ↥Y ≤ CFSG.pRank q ↥Z :=
  ComponentClassification.FooteLit.pRank_le_pRank_of_injective hq (Subgroup.inclusion h) (Subgroup.inclusion_injective h)

end CFSG.RankThree.PartOne.Quotient36

namespace CFSG.ComponentClassification.GSLit

public theorem _root_.CFSG.ComponentClassification.GrSLit.GrS5.pRank_le_of_injective' {A B : Type*} [Group A] [Group B] [Finite A] [Finite B]
    (f : A →* B) (hf : Function.Injective f) : CFSG.pRank 2 A ≤ CFSG.pRank 2 B := by
  rw [SectionRank.pRank_eq_open_pRank_top, SectionRank.pRank_eq_open_pRank_top]
  exact SectionRank.pRank_top_le_of_injective (by norm_num) f hf

end CFSG.ComponentClassification.GSLit

namespace CFSG.ComponentClassification.GSThmB.X11

public theorem _root_.CFSG.GH74.GLS.C3.Layer1.Back.pRank_mono' {G : Type} [Group G] [Finite G] {K N : Subgroup G} (h : K ≤ N) :
    CFSG.pRank 2 K ≤ CFSG.pRank 2 N := by
  rw [SectionRank.pRank_eq_open_pRank_top, SectionRank.pRank_eq_open_pRank_top]
  exact SectionRank.pRank_top_le_of_injective one_lt_two (Subgroup.inclusion h)
    (Subgroup.inclusion_injective h)

end CFSG.ComponentClassification.GSThmB.X11

namespace CFSG.GH74.GLS.Th2Sig6
open Subgroup
variable {G : Type} [Group G]

public theorem _root_.CFSG.RankThree.PartTwo.Sec21.FF84.S4.isEA_of_le {A B : Subgroup G} (hA : CFSG.IsElementaryAbelian 2 ↥A)
    (hBA : B ≤ A) : CFSG.IsElementaryAbelian 2 ↥B := by
  rw [CFSG.SectionRank.isElementaryAbelian_iff_isElemAbelian] at hA ⊢
  exact ⟨⟨⟨fun x y => Subtype.ext (show (x : G) * y = y * x from congrArg Subtype.val
    (hA.1.is_comm.comm (⟨x, hBA x.2⟩ : A) ⟨y, hBA y.2⟩))⟩⟩, fun x hx => hA.2 x (hBA hx)⟩

end CFSG.GH74.GLS.Th2Sig6

namespace CFSG.RankThree.PartOne.Quotient36

public theorem pRank_congr_mulEquiv {q : ℕ} (hq : 1 < q) {H H' : Type*} [Group H] [Group H']
    [Finite H] [Finite H'] (e : H ≃* H') : CFSG.pRank q H = CFSG.pRank q H' := by
  rw [CFSG.SectionRank.pRank_eq_open_pRank_top, CFSG.SectionRank.pRank_eq_open_pRank_top]
  exact CFSG.SectionRank.pRank_top_eq_of_mulEquiv hq e

end CFSG.RankThree.PartOne.Quotient36

namespace CFSG.RankThree.PartTwo.Sec14.Ronan1422IQB
open CFSG
open scoped commutatorElement

public theorem isQuasisimple_of_open {Q : Type*} [Group Q] (h : CFSG.Open.IsQuasisimple Q) :
    CFSG.IsQuasisimple Q := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨⟨h1⟩, h2, ?_⟩
  by_contra hc
  push Not at hc
  have hZ : commutator Q ≤ Subgroup.center Q := by
    rw [commutator_def, Subgroup.commutator_le]
    intro x _ y _
    rw [← QuotientGroup.eq_one_iff]
    change QuotientGroup.mk' (Subgroup.center Q) ⁅x, y⁆ = 1
    rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    exact hc _ _
  rw [h1] at hZ
  have hall : ∀ q : Q ⧸ Subgroup.center Q, q = 1 := fun q => by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    exact (QuotientGroup.eq_one_iff x).mpr (hZ (Subgroup.mem_top x))
  obtain ⟨a, b, hab⟩ := exists_pair_ne (Q ⧸ Subgroup.center Q)
  exact hab ((hall a).trans (hall b).symm)

end CFSG.RankThree.PartTwo.Sec14.Ronan1422IQB

namespace CFSG.GH74.GLS.Th2

public theorem pRank_two_eq_of_mulEquiv {A B : Type*} [Group A] [Group B] [Finite A] [Finite B]
    (e : A ≃* B) : CFSG.pRank 2 A = CFSG.pRank 2 B := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [CFSG.SectionRank.pRank_eq_open_pRank_top, CFSG.SectionRank.pRank_eq_open_pRank_top]
  exact CFSG.SectionRank.pRank_top_eq_of_mulEquiv one_lt_two e

end CFSG.GH74.GLS.Th2

namespace CFSG.LocalAnalysis.UniquenessCase.UC6.K318
open Subgroup
open CFSG.SectionRank
open scoped commutatorElement
variable {L : Type} [Group L] [Finite L]

public theorem pRank_le_of_le {q : ℕ} (hq : 1 < q) {Q Y : Subgroup L} (hQY : Q ≤ Y) (D : Subgroup Q) :
    CFSG.pRank q D ≤ CFSG.Open.pRank q Y := by
  rw [pRank_eq_open_pRank_top]
  have hf : Function.Injective (Q.subtype.comp D.subtype) :=
    Q.subtype_injective.comp D.subtype_injective
  refine (pRank_le_map hq _ hf ⊤).trans (pRank_mono hq ?_)
  rintro _ ⟨d, -, rfl⟩
  exact hQY (d : Q).2

end CFSG.LocalAnalysis.UniquenessCase.UC6.K318

namespace CFSG.QuasithinUnique.Setup.Layer
open CFSG.Open
open scoped Multiplicative commutatorElement
variable {G : Type} [Group G] {P : Subgroup G}

public theorem isElementaryAbelian_subgroupOf {A P : Subgroup G} (hA : IsElemAbelian 2 A) :
    CFSG.IsElementaryAbelian 2 ↥(A.subgroupOf P) := by
  refine { is_comm := ⟨fun a b => ?_⟩, exponent_dvd_p := ?_ }
  · apply Subtype.ext
    apply Subtype.ext
    have := congrArg Subtype.val
      (hA.1.is_comm.comm ⟨((a : ↥P) : G), a.2⟩ ⟨((b : ↥P) : G), b.2⟩)
    exact this
  · refine Monoid.exponent_dvd_of_forall_pow_eq_one fun g => ?_
    apply Subtype.ext
    apply Subtype.ext
    exact hA.2 _ g.2

end CFSG.QuasithinUnique.Setup.Layer
