module

public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.ElementaryAbelian
import CFSG.LocalAnalysis.SectionRank.SQT
public import CFSG.Open.LocalVocabulary
import CFSG.LocalAnalysis.SectionRank.PRank
import CFSG.Shared.LocalAnalysis.SectionRank.SQT

public section

namespace CFSG.Open

variable {G : Type*} [Group G] {p : ℕ} {E : Subgroup G}

theorem IsElemAbelian.isElementaryAbelian (h : IsElemAbelian p E) :
    CFSG.IsElementaryAbelian p E :=
  isElemAbelian_iff_isElementaryAbelian.mp h

theorem isElemAbelian_of_isElementaryAbelian [h : CFSG.IsElementaryAbelian p E] :
    IsElemAbelian p E :=
  isElemAbelian_iff_isElementaryAbelian.mpr h

theorem IsElemAbelian.mono {F : Subgroup G} (h : IsElemAbelian p E) (hFE : F ≤ E) :
    IsElemAbelian p F := by
  have := h.1
  refine ⟨⟨⟨fun a b => ?_⟩⟩, fun x hx => h.2 x (hFE hx)⟩
  have hc := congrArg Subtype.val (mul_comm' (⟨a, hFE a.2⟩ : E) ⟨b, hFE b.2⟩)
  exact Subtype.ext (by simpa using hc)

theorem IsElemAbelian.subgroupOf (h : IsElemAbelian p E) (K : Subgroup G) :
    IsElemAbelian p (E.subgroupOf K) := by
  have := h.1
  refine ⟨⟨⟨fun x y => ?_⟩⟩, fun x hx => ?_⟩
  · have hc := congrArg Subtype.val (mul_comm' (⟨((x : K) : G), x.2⟩ : E) ⟨((y : K) : G), y.2⟩)
    apply Subtype.ext
    apply Subtype.ext
    simpa using hc
  · apply Subtype.ext
    rw [Subgroup.coe_pow, Subgroup.coe_one]
    exact h.2 _ hx

theorem IsElemAbelian.map {H : Type*} [Group H] (h : IsElemAbelian p E) (f : G →* H) :
    IsElemAbelian p (E.map f) :=
  CFSG.SectionRank.isElemAbelian_map h f

theorem IsElemAbelian.isPGroup (h : IsElemAbelian p E) : IsPGroup p E :=
  fun y => ⟨1, Subtype.ext (by simpa using h.2 y y.2)⟩

end CFSG.Open

namespace CFSG

theorem IsElementaryAbelian.of_le {G : Type*} [Group G] {p : ℕ} {A B : Subgroup G}
    (hA : IsElementaryAbelian p A) (hBA : B ≤ A) : IsElementaryAbelian p B :=
  Open.isElemAbelian_iff_isElementaryAbelian.mp
    ((Open.isElemAbelian_iff_isElementaryAbelian.mpr hA).mono hBA)

theorem IsElementaryAbelian.subgroup_map {G H : Type*} [Group G] [Group H] {p : ℕ}
    {A : Subgroup G} (hA : IsElementaryAbelian p A) (f : G →* H) :
    IsElementaryAbelian p (A.map f) :=
  Open.isElemAbelian_iff_isElementaryAbelian.mp
    ((Open.isElemAbelian_iff_isElementaryAbelian.mpr hA).map f)

theorem IsElementaryAbelian.of_mulEquiv {p : ℕ} {A B : Type*} [Group A] [Group B] (e : A ≃* B)
    (h : IsElementaryAbelian p A) : IsElementaryAbelian p B where
  toIsMulCommutative := ⟨⟨fun a b => by
    have := h.toIsMulCommutative
    apply e.symm.injective
    rw [map_mul, map_mul, mul_comm' (e.symm a)]⟩⟩
  exponent_dvd_p := Monoid.exponent_eq_of_mulEquiv e ▸ h.exponent_dvd_p

end CFSG

end

namespace CFSG.LocalAnalysis.GLTheoremB.MovingAround.Claims135
open CFSG.Open
variable {G : Type} [Group G] [Finite G]

public theorem exists_plane_of_two_le_pRank {X : Subgroup G} (hX : 2 ≤ CFSG.Open.pRank 3 X) :
    ∃ Q : Subgroup G, Q ≤ X ∧ IsElemAbelian 3 Q ∧ Nat.card Q = 3 ^ 2 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨E, hEX, hE, hEc⟩ := CFSG.SectionRank.exists_pRank (by norm_num : 1 < 3) X
  obtain ⟨Q0, hQ0⟩ := Sylow.exists_subgroup_card_pow_prime 3
    (show 3 ^ 2 ∣ Nat.card E by rw [hEc]; exact pow_dvd_pow 3 hX)
  refine ⟨Q0.map E.subtype, (Subgroup.map_subtype_le Q0).trans hEX,
    CFSG.Open.IsElemAbelian.mono hE (Subgroup.map_subtype_le Q0), ?_⟩
  rw [Subgroup.card_map_of_injective E.subtype_injective, hQ0]

end CFSG.LocalAnalysis.GLTheoremB.MovingAround.Claims135

namespace CFSG.Goldschmidt.SStarTransport
open CFSG.Open
open scoped Pointwise

public theorem _root_.CFSG.RankThree.PartTwo.Sec17.C174.a1_isElemAbelian_map {G G' : Type*} [Group G] [Group G'] {p : ℕ} {E : Subgroup G}
    (hE : IsElemAbelian p E) (f : G →* G') : IsElemAbelian p (E.map f) :=
  CFSG.Open.IsElemAbelian.map hE _

end CFSG.Goldschmidt.SStarTransport

namespace CFSG.GH74.Uniqueness.SU.SU1
open Subgroup
variable {G : Type*} [Group G] [Finite G] {p : ℕ}

omit [Finite G] in
public theorem rank_set_nonempty (p : ℕ) (H : Subgroup G) :
    {k | ∃ E : Subgroup G, E ≤ H ∧ Open.IsElemAbelian p E ∧ Nat.card E = p ^ k}.Nonempty :=
  ⟨0, ⊥, bot_le, LocalAnalysis.UniquenessCase.PartOne.Section8.isElemAbelian_bot_aux p, by simp⟩

end CFSG.GH74.Uniqueness.SU.SU1

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Open

public theorem s16g_card_le_pow_of_pRank {G : Type*} [Group G] [Finite G] {p : ℕ}
    (hp : p.Prime) {H F : Subgroup G} (hFH : F ≤ H) (hF : IsElemAbelian p F) {r : ℕ}
    (hr : Open.pRank p H ≤ r) : Nat.card F ≤ p ^ r := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, hk⟩ := hF.isPGroup.exists_card_eq
  rw [hk]
  exact Nat.pow_le_pow_right hp.pos ((CFSG.SectionRank.le_pRank hp.one_lt hFH hF hk).trans hr)

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.CGT.Timmesfeld75
open CFSG.Open
open scoped commutatorElement Pointwise
variable {G : Type} [Group G] {U : Subgroup G}

end CFSG.CGT.Timmesfeld75

namespace CFSG.LocalAnalysis.RankThreeTheoremC.WeakClosureHeis

public theorem card_lt_of_no_elemAbelian {G : Type} [Group G] {p k : ℕ} (hp : p.Prime)
    (hno : ∀ E : Subgroup G, CFSG.Open.IsElemAbelian p E → Nat.card E = p ^ k → False)
    (F : Subgroup G) (hF : CFSG.Open.IsElemAbelian p F) : Nat.card F < p ^ k := by
  by_contra h
  push Not at h
  obtain ⟨F', hF'⟩ := Sylow.exists_subgroup_card_pow_prime_of_le_card hp hF.isPGroup h
  refine hno (F'.map F.subtype) (hF.mono (Subgroup.map_subtype_le F')) ?_
  rw [Subgroup.card_map_of_injective F.subtype_injective, hF']

end CFSG.LocalAnalysis.RankThreeTheoremC.WeakClosureHeis

namespace CFSG.HardMathSupport.Meierfrankenfeld.GeneralFF
variable {G : Type*} [Group G]

public theorem _root_.CFSG.Quasithin.SteinbergBK.isElementaryAbelian_of_le_of_isElementaryAbelian {A B : Subgroup G} (hA : CFSG.IsElementaryAbelian 2 A)
    (hBA : B ≤ A) : CFSG.IsElementaryAbelian 2 B := CFSG.IsElementaryAbelian.of_le hA hBA

end CFSG.HardMathSupport.Meierfrankenfeld.GeneralFF

namespace CFSG.GH74.Generic.BProg.B3.S3SD7DichGen

public theorem _root_.CFSG.Quasithin.B15P4.isElementaryAbelian_two_of_le {G : Type*} [Group G] {E F : Subgroup G}
    [hE : IsElementaryAbelian 2 ↥E] (h : F ≤ E) : IsElementaryAbelian 2 ↥F :=
  CFSG.IsElementaryAbelian.of_le inferInstance h

end CFSG.GH74.Generic.BProg.B3.S3SD7DichGen

namespace CFSG.CGT.T75M
open CFSG.Open
open scoped commutatorElement

end CFSG.CGT.T75M

namespace CFSG.Quasithin.A318P
open CFSG.Open

public theorem _root_.CFSG.LocalAnalysis.GorensteinLyons.SteinbergBK.isElemAbelian_subgroupOf_of_le {G : Type*} [Group G] {p : ℕ} {E H : Subgroup G}
    (hE : IsElemAbelian p E) : IsElemAbelian p (E.subgroupOf H) :=
  CFSG.Open.IsElemAbelian.subgroupOf hE H

end CFSG.Quasithin.A318P

namespace CFSG.LocalAnalysis.RankThreeUC.S15
open CFSG.Open
open Subgroup

public theorem pRank_normalizer_le_one_aux_order9 {X : Type} [Group X] [Finite X] {Q : Subgroup X}
    (hQ : 2 ≤ CFSG.Open.pRank 3 Q) : ∃ E ≤ Q, IsElemAbelian 3 E ∧ Nat.card E = 9 := by
  obtain ⟨E, hEQ, hE, hcard⟩ := CFSG.SectionRank.exists_pRank (by norm_num : 1 < 3) Q
  have hdvd : 3 ^ 2 ∣ Nat.card E := hcard ▸ pow_dvd_pow 3 hQ
  obtain ⟨K, hK⟩ := Sylow.exists_subgroup_card_pow_prime (G := E) 3 hdvd
  have hle : K.map E.subtype ≤ E := Subgroup.map_subtype_le K
  refine ⟨K.map E.subtype, hle.trans hEQ, CFSG.Open.IsElemAbelian.mono hE hle, ?_⟩
  rw [Subgroup.card_map_of_injective E.subtype_injective, hK]
  norm_num

end CFSG.LocalAnalysis.RankThreeUC.S15

namespace CFSG

public theorem _root_.CFSG.LocalAnalysis.GLTheoremA.rk2_pRank_eq_zero_of_not_dvd {G : Type} [Group G] [Finite G] {p : Nat} (hp : p.Prime)
    (h : ¬ p ∣ Nat.card G) : CFSG.Open.pRank p (⊤ : Subgroup G) = 0 := by
  refine le_antisymm ?_ (Nat.zero_le _)
  refine CFSG.SectionRank.pRank_le hp.one_lt (k := 0) (fun E _ hE => ?_)
  rw [pow_zero]
  have : Fact p.Prime := ⟨hp⟩
  rcases hE.isPGroup.card_eq_or_dvd with h1 | hdvd
  · exact h1.le
  · exact absurd (hdvd.trans (Subgroup.card_subgroup_dvd_card E)) h

end CFSG

namespace CFSG.HardMathSupport.Timmesfeld.Tables.T1b
open CFSG.Open

end CFSG.HardMathSupport.Timmesfeld.Tables.T1b

namespace CFSG.LocalAnalysis.EvenBN.U5
open Subgroup
open scoped commutatorElement
variable {G : Type} [Group G]

public theorem _root_.CFSG.GH74.GLS.isElementaryAbelian_le {X Y : Subgroup G} (hY : CFSG.IsElementaryAbelian 2 Y)
    (hXY : X ≤ Y) : CFSG.IsElementaryAbelian 2 X := CFSG.IsElementaryAbelian.of_le hY hXY

end CFSG.LocalAnalysis.EvenBN.U5

namespace CFSG.Quasithin.Fan86.Sigma3
open CFSG.Open
variable {H : Type*} [Group H] [Finite H]

end CFSG.Quasithin.Fan86.Sigma3

namespace GL83.I713
open CFSG.Open
variable {p : ℕ}

public theorem _root_.CFSG.StandardType.kgLangInnerAux_isElemAbelian_of_le {G : Type*} [Group G] {E F : Subgroup G} (hF : IsElemAbelian p F)
    (hEF : E ≤ F) : IsElemAbelian p E := by
  exact CFSG.Open.IsElemAbelian.mono hF hEF

end GL83.I713

namespace CFSG.LocalAnalysis.RankThreeTheoremC
open CFSG.Open
open Subgroup

public theorem wreath65_isElemAbelian_of_le {G : Type*} [Group G] {A B : Subgroup G}
    (hBA : B ≤ A) (hA : IsElemAbelian 3 A) : IsElemAbelian 3 B :=
  CFSG.Open.IsElemAbelian.mono hA hBA

end CFSG.LocalAnalysis.RankThreeTheoremC

namespace CFSG.LieType.Chevalley.OddG2F4E8AllInvolution

end CFSG.LieType.Chevalley.OddG2F4E8AllInvolution

namespace CFSG.HardMathSupport.Timmesfeld.CrossChar
open CFSG.Open

end CFSG.HardMathSupport.Timmesfeld.CrossChar

namespace CFSG.LocalAnalysis.UniquenessCase.UCK
open Subgroup
open CFSG.Open
variable {G : Type} [Group G] [Finite G]

public theorem _root_.CFSG.LocalAnalysis.GLTheoremB.MovingAround.Lemma118R.card_eq_pow_of_elemAb {p : ℕ} [Fact p.Prime] {A : Subgroup G} (hA : IsElemAbelian p A) :
    ∃ k : ℕ, Nat.card A = p ^ k :=
  hA.isPGroup.exists_card_eq

end CFSG.LocalAnalysis.UniquenessCase.UCK

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo.Sixteen21

public theorem one_le_pRank_of_dvd_card {Q : Type*} [Group Q] [Finite Q] (J : Subgroup Q)
    {r : ℕ} (hr : r.Prime) (hd : r ∣ Nat.card J) : 1 ≤ CFSG.Open.pRank r J := by
  have : Fact r.Prime := ⟨hr⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' r hd
  have hx' : orderOf (x : Q) = r := (Subgroup.orderOf_coe x).trans hx
  refine CFSG.SectionRank.le_pRank (p := r) (H := J) (E := Subgroup.zpowers (x : Q)) (k := 1)
    hr.one_lt (Subgroup.zpowers_le.2 x.2) ?_ ?_
  · exact Quasithin.isElemAbelian_zpowers_of_pow_eq_one (by rw [← hx']; exact pow_orderOf_eq_one (x : Q))
  · rw [Nat.card_zpowers, hx', pow_one]

end CFSG.LocalAnalysis.UniquenessCase.PartTwo.Sixteen21

namespace CFSG.LocalAnalysis.WeakClosure81
open CFSG.Open
open Subgroup

public theorem rank_transport {Y Y' : Type} [Group Y] [Group Y'] (e : Y ≃* Y') {N : ℕ}
    (h : ∀ E : Subgroup Y', IsElemAbelian 2 E → Nat.card E ≤ N) :
    ∀ E : Subgroup Y, IsElemAbelian 2 E → Nat.card E ≤ N := by
  intro E hE
  have hmap : IsElemAbelian 2 (E.map e.toMonoidHom) := hE.map e.toMonoidHom
  have hcard : Nat.card (E.map e.toMonoidHom) = Nat.card E :=
    Subgroup.card_map_of_injective e.injective
  rw [← hcard]
  exact h _ hmap

end CFSG.LocalAnalysis.WeakClosure81

namespace CFSG.RankThree.PartTwo.Sec18

public theorem _root_.CFSG.RankThree.PartTwo.Sec4.Ronan148S.card_le_of_pRank_le {Q : Type} [Group Q] [Finite Q] {r : ℕ}
    (hQ : CFSG.Open.pRank 3 (⊤ : Subgroup Q) ≤ r) {E : Subgroup Q}
    (hE : CFSG.Open.IsElemAbelian 3 E) : Nat.card E ≤ 3 ^ r := by
  obtain ⟨k, hk⟩ := hE.isPGroup.exists_card_eq
  have hkr : k ≤ CFSG.Open.pRank 3 (⊤ : Subgroup Q) :=
    CFSG.SectionRank.le_pRank (p := 3) (by norm_num) le_top hE hk
  rw [hk]
  exact Nat.pow_le_pow_right (by norm_num) (hkr.trans hQ)

end CFSG.RankThree.PartTwo.Sec18

namespace CFSG.LocalAnalysis.GLTheoremB.MovingAround.Lemma118R
open CFSG.Open
open CFSG.LocalAnalysis.GLTheoremB
open scoped Pointwise
variable {H : Type} [Group H] [Finite H]

public theorem card_le_pow_pRank {p : ℕ} [hp : Fact p.Prime] {K E : Subgroup H} (hEK : E ≤ K)
    (hE : IsElemAbelian p E) : Nat.card E ≤ p ^ CFSG.Open.pRank p K := by
  obtain ⟨k, hk⟩ := card_eq_pow_of_elemAb hE
  rw [hk]
  exact Nat.pow_le_pow_right hp.out.pos (CFSG.SectionRank.le_pRank hp.out.one_lt hEK hE hk)

end CFSG.LocalAnalysis.GLTheoremB.MovingAround.Lemma118R

namespace CFSG.LocalAnalysis.GorensteinLyons.SteinbergCH

public theorem isElementaryAbelian_of_mulEquiv {X Y : Type*} [Group X] [Group Y] {p : ℕ} (e : X ≃* Y)
    [hY : CFSG.IsElementaryAbelian p Y] : CFSG.IsElementaryAbelian p X :=
  CFSG.IsElementaryAbelian.of_mulEquiv e.symm inferInstance

end CFSG.LocalAnalysis.GorensteinLyons.SteinbergCH

namespace CFSG.HardMathSupport.Solomon.Proving
open CFSG.Open
variable {p : ℕ}

public theorem isElemAbelian_map_hom {K N : Type*} [Group K] [Group N] {E : Subgroup K}
    (f : K →* N) (hE : IsElemAbelian p E) : IsElemAbelian p (E.map f) :=
  CFSG.Open.IsElemAbelian.map hE _

end CFSG.HardMathSupport.Solomon.Proving

namespace CFSG.ShultStronglyClosedTI

public theorem elementary_subgroup_of_le {G : Type*} [Group G] {n : ℕ} {H K : Subgroup G}
    [IsElementaryAbelian n K] (h : H ≤ K) : IsElementaryAbelian n H :=
  CFSG.IsElementaryAbelian.of_le inferInstance h

end CFSG.ShultStronglyClosedTI
