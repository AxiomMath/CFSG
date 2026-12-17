module

public import Mathlib
public import CFSG.Open.LocalVocabulary

public section

namespace CFSG.Assembly

export CFSG.Open (pCore pCoreOf IsElemAbelian pRank twoRank IsTwoLocal IsCharTwoType evenRank)

@[expose] def IsQuasisimple (G : Type*) [Group G] : Prop :=
  commutator G = ⊤ ∧ IsSimpleGroup (G ⧸ Subgroup.center G)

inductive IsSubnormal {G : Type*} [Group G] : Subgroup G → Subgroup G → Prop
  | refl (H : Subgroup G) : IsSubnormal H H
  | step {H M K : Subgroup G} : H ≤ M → (H.subgroupOf M).Normal → IsSubnormal M K →
      IsSubnormal H K

@[expose] def IsComponentOf {G : Type*} [Group G] (L K : Subgroup G) : Prop :=
  L ≤ K ∧ IsSubnormal L K ∧ IsQuasisimple L

@[expose] def oddCore (H : Type*) [Group H] : Subgroup H :=
  sSup {N : Subgroup H | N.Normal ∧ Odd (Nat.card N)}

instance oddCore_normal (H : Type*) [Group H] : (oddCore H).Normal :=
  Subgroup.sSup_normal _ fun _ hN => hN.1

@[expose] def IsComponentType (G : Type*) [Group G] : Prop :=
  ∃ t : G, orderOf t = 2 ∧
    ∃ L : Subgroup (Subgroup.centralizer ({t} : Set G) ⧸
        oddCore (Subgroup.centralizer ({t} : Set G))),
      IsComponentOf L ⊤

@[expose] def involutionGraph (G : Type*) [Group G] : SimpleGraph {t : G // orderOf t = 2} :=
  SimpleGraph.fromRel fun s t => (s : G) * t = t * s

end CFSG.Assembly

end

namespace CFSG

public theorem _root_.CFSG.openPCoreOf_eq_map_pCore (p : ℕ) {G : Type*} [Group G] (H : Subgroup G) :
    Assembly.pCoreOf p H = (CFSG.pCore p H).map H.subtype :=
  rfl

end CFSG

namespace CFSG.RankThree.PartTwo.Sec18.Item185Proof
open CFSG
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem irr_isElemAbelian_inf {X : Subgroup G} (hX : CFSG.Assembly.IsElemAbelian 3 X)
    (L : Subgroup G) : CFSG.Assembly.IsElemAbelian 3 (X ⊓ L) :=
  ⟨⟨⟨fun a b => Subtype.ext (show (a : G) * b = b * a from
      congrArg (Subtype.val : X → G) (hX.1.is_comm.comm ⟨a, a.2.1⟩ ⟨b, b.2.1⟩))⟩⟩,
    fun x hx => hX.2 x hx.1⟩

end CFSG.RankThree.PartTwo.Sec18.Item185Proof

namespace CFSG.RankThree.PartTwo.Sec12
open CFSG
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

end CFSG.RankThree.PartTwo.Sec12

namespace CFSG.StandardType.LieKnownR2.POmega

public theorem pomega_ns_of_component {X : Type} [Group X] {J G₀ D : Subgroup X}
    (h : CFSG.Assembly.IsComponentOf J (G₀ ⊓ Subgroup.centralizer (D : Set X))) :
    ¬ Group.IsSolvable ↥J := by
  have : Group.IsPerfect ↥J := Group.isPerfect_def.mpr h.2.2.1
  have : IsSimpleGroup (↥J ⧸ Subgroup.center ↥J) := h.2.2.2
  have : Nontrivial ↥J := (QuotientGroup.mk'_surjective (Subgroup.center ↥J)).nontrivial
  exact Group.IsPerfect.not_isSolvable ↥J

end CFSG.StandardType.LieKnownR2.POmega

namespace CFSG.StandardType
open CFSG.Assembly
open scoped commutatorElement
variable {G : Type} [Group G]

public theorem ggComponent_perfect {L H : Subgroup G} (hL : CFSG.Assembly.IsComponentOf L H) :
    ⁅L, L⁆ = L :=
  Subgroup.isPerfect_iff.mp (Group.isPerfect_def.mpr hL.2.2.1)

end CFSG.StandardType

namespace CFSG.StandardType

public theorem ggFieldOuterInvPSp_false_of_component {G : Type} [Group G]
    {X L : Subgroup G} (hX : Group.IsSolvable ↥X) (hL : CFSG.Assembly.IsComponentOf L X) :
    False := by
  have : Group.IsSolvable ↥X := hX
  have hLsol : Group.IsSolvable ↥L :=
    Group.isSolvable_of_isSolvable_injective (f := Subgroup.inclusion hL.1)
      (Subgroup.inclusion_injective hL.1)
  have : Group.IsPerfect ↥L := ⟨hL.2.2.1⟩
  have := hL.2.2.2
  have : Nontrivial ↥L := (QuotientGroup.mk'_surjective (Subgroup.center ↥L)).nontrivial
  exact Group.IsPerfect.not_isSolvable ↥L hLsol

end CFSG.StandardType

namespace CFSG.StandardType
open CFSG.Assembly

public theorem ggIsQuasisimple_of_mulEquiv {A B : Type*} [Group A] [Group B] (e : A ≃* B)
    (h : IsQuasisimple A) : IsQuasisimple B := by
  have hrange : (e : A →* B).range = ⊤ := MonoidHom.range_eq_top.mpr e.surjective
  have hmap : (commutator A).map (e : A →* B) = commutator B := by
    rw [commutator_def, Subgroup.map_commutator, Subgroup.map_top, hrange, commutator_def]
  refine ⟨?_, ?_⟩
  · rw [← hmap, h.1, Subgroup.map_top]
    exact hrange
  · have hcenter : (Subgroup.center A).map (e : A →* B) = Subgroup.center B :=
      Subgroup.map_center_eq e
    have e' : A ⧸ Subgroup.center A ≃* B ⧸ Subgroup.center B :=
      QuotientGroup.congr (Subgroup.center A) (Subgroup.center B) e hcenter
    exact (MulEquiv.isSimpleGroup_congr e').mp h.2

end CFSG.StandardType

namespace CFSG.GH74.KGroups.TwoM12
open Subgroup

public theorem _root_.CFSG.ComponentClassification.ExcSelector.assembly_isQuasisimple_of_equiv {A B : Type} [Group A] [Group B] (e : A ≃* B)
    (h : CFSG.Assembly.IsQuasisimple A) : CFSG.Assembly.IsQuasisimple B := by
  refine ⟨?_, ?_⟩
  · have := (map_commutator_eq e.toMonoidHom)
    rw [h.1, MonoidHom.range_eq_top.mpr e.surjective, ← _root_.commutator_def] at this
    rw [← this, ← MonoidHom.range_eq_map, MonoidHom.range_eq_top.mpr e.surjective]
  · exact (MulEquiv.isSimpleGroup_congr
      (QuotientGroup.congr (center A) (center B) e (map_center_eq e))).mp h.2

end CFSG.GH74.KGroups.TwoM12

namespace CFSG.StandardType.GGSixE6Two
variable {G : Type} [Group G]

public theorem exists_mem_center_of_mem_center_quotient (hq : CFSG.Assembly.IsQuasisimple G)
    {K : Subgroup G} [K.Normal] (hK : K ≤ Subgroup.center G) {z : G ⧸ K}
    (hz : z ∈ Subgroup.center (G ⧸ K)) :
    ∃ g ∈ Subgroup.center G, (g : G ⧸ K) = z := by
  have : Group.IsPerfect G := Group.isPerfect_def.mpr hq.1
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective K z
  refine ⟨g, ?_, ?_⟩
  · have hgz : (QuotientGroup.mk' (Subgroup.center G)) g ∈
        Subgroup.center (G ⧸ Subgroup.center G) := by
      rw [Subgroup.mem_center_iff]
      intro y
      obtain ⟨h, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center G) y
      rw [← map_mul, ← map_mul]
      simp only [QuotientGroup.mk'_apply]
      rw [QuotientGroup.eq]
      have hcomm : (QuotientGroup.mk' K) (h * g) = (QuotientGroup.mk' K) (g * h) := by
        have hc := (Subgroup.mem_center_iff.mp hz) (QuotientGroup.mk' K h)
        rwa [← map_mul, ← map_mul] at hc
      have hcomm' : ((h * g : G) : G ⧸ K) = ((g * h : G) : G ⧸ K) := by
        simpa only [QuotientGroup.mk'_apply] using hcomm
      exact hK (QuotientGroup.eq.mp hcomm')
    rw [Group.IsPerfect.center_quotient_center_eq_bot G] at hgz
    rw [Subgroup.mem_bot] at hgz
    rw [← QuotientGroup.ker_mk' (Subgroup.center G), MonoidHom.mem_ker]
    exact hgz
  · exact (QuotientGroup.mk'_apply K g).symm

end CFSG.StandardType.GGSixE6Two

namespace CFSG.StandardType
open CFSG
open CFSG.Assembly
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem gg6C_commutator_eq_self {N : Subgroup G} (hN : CFSG.Assembly.IsQuasisimple ↥N) :
    ⁅N, N⁆ = N := by
  have : Group.IsPerfect ↥N := ⟨hN.1⟩
  exact Subgroup.commutator_eq_self

end CFSG.StandardType

namespace CFSG.StandardType.TableCRes

public theorem tcNe_bot_of_isQuasisimple {U : Type*} [Group U] {L : Subgroup U}
    (hL : CFSG.Assembly.IsQuasisimple L) : L ≠ ⊥ := by
  intro h
  have : Nontrivial (↥L ⧸ Subgroup.center ↥L) := hL.2.toNontrivial
  obtain ⟨a, b, hab⟩ := exists_pair_ne (↥L ⧸ Subgroup.center ↥L)
  obtain ⟨a', rfl⟩ := QuotientGroup.mk_surjective a
  obtain ⟨b', rfl⟩ := QuotientGroup.mk_surjective b
  apply hab
  have h1 : (a' : U) = 1 := (Subgroup.eq_bot_iff_forall L).mp h _ a'.2
  have h2 : (b' : U) = 1 := (Subgroup.eq_bot_iff_forall L).mp h _ b'.2
  have : a' = b' := Subtype.ext (h1.trans h2.symm)
  rw [this]

end CFSG.StandardType.TableCRes

namespace CFSG.Assembly.Dichotomy
variable {G : Type*} [Group G]

public theorem _root_.CFSG.Assembly.Dichotomy.tt_le_centralizer_self {p : ℕ} {V : Subgroup G} (hV : IsElemAbelian p V) :
    V ≤ Subgroup.centralizer (V : Set G) := by
  intro v hv
  rw [Subgroup.mem_centralizer_iff]
  intro w hw
  exact congrArg Subtype.val (hV.1.is_comm.comm (⟨w, hw⟩ : V) ⟨v, hv⟩)

end CFSG.Assembly.Dichotomy

namespace CFSG.ComponentClassification.OutcomeLocal
open Subgroup

public theorem _root_.CFSG.ComponentClassification.OutcomeLocal.exists_ne_commute_of_isQuasisimple {G : Type*} [Group G] {L : Subgroup G}
    (hL : CFSG.Assembly.IsQuasisimple L) : ∃ x y : L, x * y ≠ y * x := by
  have : Group.IsPerfect L := ⟨hL.1⟩
  have : IsSimpleGroup (L ⧸ center L) := hL.2
  have : Nontrivial L := (QuotientGroup.mk'_surjective (center L)).nontrivial
  by_contra hc
  push Not at hc
  exact Group.IsPerfect.not_isMulCommutative L (isMulCommutative_iff.mpr hc)

end CFSG.ComponentClassification.OutcomeLocal

namespace CFSG.LocalAnalysis.ComponentInitial.SteinbergCF
open Subgroup

public theorem _root_.CFSG.StandardType.ggIsQuasisimple_of_simple {Q : Type*} [Group Q] [IsSimpleGroup Q]
    (hQ : ∃ a b : Q, a * b ≠ b * a) : CFSG.Assembly.IsQuasisimple Q := by
  obtain ⟨a, b, hab⟩ := hQ
  have hZ : center Q = ⊥ := by
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (center Q) with h | h
    · exact h
    · exact absurd (mem_center_iff.mp (by rw [h]; exact mem_top b) a) hab
  refine ⟨?_, ?_⟩
  · rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (commutator Q) with h | h
    · refine absurd ?_ hab
      rw [← commutatorElement_eq_one_iff_mul_comm, ← mem_bot, ← h, commutator_def]
      exact commutator_mem_commutator (mem_top a) (mem_top b)
    · exact h
  · let e : Q ⧸ center Q ≃* Q :=
      (QuotientGroup.quotientMulEquivOfEq hZ).trans QuotientGroup.quotientBot
    exact e.isSimpleGroup

end CFSG.LocalAnalysis.ComponentInitial.SteinbergCF

namespace CFSG.RankThree.PartTwo.Sec13.RonanStep131b

public theorem maximal_subgroupOf_of_le {G : Type} [Group G] {A C : Subgroup G}
    (hA : ∀ B : Subgroup G, CFSG.Assembly.IsElemAbelian 3 B → A ≤ B → B = A)
    (hAe : CFSG.Assembly.IsElemAbelian 3 A) (hAC : A ≤ C) :
    Maximal (fun B : Subgroup C => CFSG.Assembly.IsElemAbelian 3 B) (A.subgroupOf C) := by
  have hcomm : ∀ y ∈ A, ∀ z ∈ A, y * z = z * y := fun y hy z hz =>
    congrArg Subtype.val (hAe.1.is_comm.comm ⟨y, hy⟩ ⟨z, hz⟩)
  refine ⟨⟨⟨⟨fun x y => Subtype.ext (Subtype.ext (hcomm _ (Subgroup.mem_subgroupOf.mp x.2) _
      (Subgroup.mem_subgroupOf.mp y.2)))⟩⟩,
      fun x hx => Subtype.ext (hAe.2 _ (Subgroup.mem_subgroupOf.mp hx))⟩, fun B hB hAB => ?_⟩
  have hBe : CFSG.Assembly.IsElemAbelian 3 (B.map C.subtype) := by
    refine ⟨⟨⟨fun x y => ?_⟩⟩, ?_⟩
    · obtain ⟨_, x, hx, rfl⟩ := x
      obtain ⟨_, y, hy, rfl⟩ := y
      apply Subtype.ext
      change (x : G) * y = y * x
      exact congrArg Subtype.val (congrArg Subtype.val (hB.1.is_comm.comm ⟨x, hx⟩ ⟨y, hy⟩))
    · rintro _ ⟨x, hx, rfl⟩
      simpa using congrArg Subtype.val (hB.2 x hx)
  have hAB' : A ≤ B.map C.subtype := fun a ha =>
    ⟨⟨a, hAC ha⟩, hAB (Subgroup.mem_subgroupOf.mpr ha), rfl⟩
  have hBA := hA _ hBe hAB'
  intro x hx
  have : (x : G) ∈ A := hBA ▸ ⟨x, hx, rfl⟩
  exact Subgroup.mem_subgroupOf.mpr this

end CFSG.RankThree.PartTwo.Sec13.RonanStep131b

namespace CFSG.RankThree.PartTwo.Sec5
open CFSG
universe u
variable {G : Type u} [Group G] [Finite G]

omit [Finite G] in
public theorem isKleinFour_of_isElemAbelian {U : Subgroup G} (hU : CFSG.Assembly.IsElemAbelian 2 U)
    (hU4 : Nat.card U = 4) : IsKleinFour U := by
  refine ⟨hU4, ?_⟩
  have hdvd : Monoid.exponent U ∣ 2 := Monoid.exponent_dvd_of_forall_pow_eq_one fun x =>
    Subtype.ext (by simpa using hU.2 x x.2)
  rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h | h
  · have : Subsingleton U := Monoid.exp_eq_one_iff.mp h
    have := Finite.card_le_one_iff_subsingleton.mpr this
    rw [hU4] at this
    norm_num at this
  · exact h

end CFSG.RankThree.PartTwo.Sec5

namespace CFSG.RankThree.PartTwo.Sec4
open CFSG
variable {G : Type} [Group G]

public theorem i19_isElemAbelian_sup {E₁ E₂ : Subgroup G} (h₁ : CFSG.Assembly.IsElemAbelian 3 E₁)
    (h₂ : CFSG.Assembly.IsElemAbelian 3 E₂) (hc : ∀ x ∈ E₁, ∀ y ∈ E₂, Commute x y) :
    CFSG.Assembly.IsElemAbelian 3 (E₁ ⊔ E₂) := by
  have hpair : (((E₁ : Set G) ∪ (E₂ : Set G))).Pairwise Commute := by
    intro x hx y hy _
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact congrArg Subtype.val (h₁.1.is_comm.comm ⟨x, hx⟩ ⟨y, hy⟩)
    · exact hc x hx y hy
    · exact (hc y hy x hx).symm
    · exact congrArg Subtype.val (h₂.1.is_comm.comm ⟨x, hx⟩ ⟨y, hy⟩)
  have hcl : E₁ ⊔ E₂ = Subgroup.closure ((E₁ : Set G) ∪ (E₂ : Set G)) := by
    rw [Subgroup.closure_union, Subgroup.closure_eq, Subgroup.closure_eq]
  rw [hcl]
  refine ⟨Subgroup.isMulCommutative_closure hpair, fun g hg => ?_⟩
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with hx | hx
    · exact h₁.2 x hx
    · exact h₂.2 x hx
  | one => exact one_pow 3
  | mul x y hx hy hx1 hy1 =>
    have hxy : Commute x y := by
      have hcomm := Subgroup.isMulCommutative_closure hpair
      exact congrArg Subtype.val (hcomm.is_comm.comm ⟨x, hx⟩ ⟨y, hy⟩)
    rw [hxy.mul_pow, hx1, hy1, mul_one]
  | inv x hx hx1 => rw [inv_pow, hx1, inv_one]

end CFSG.RankThree.PartTwo.Sec4

namespace CFSG.Assembly.Dichotomy.CentralizerContainment
open scoped commutatorElement
variable {G : Type*} [Group G]

public theorem not_isCyclic_of_elemAbelian_two {B : Subgroup G} (hB : IsElemAbelian 2 B)
    (hcard : 4 ≤ Nat.card B) : ¬ IsCyclic B := by
  intro hcyc
  let : IsCyclic B := hcyc
  obtain ⟨b, hb⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := B)
  have hbpow : b ^ 2 = 1 := Subtype.ext (hB.2 b.val b.property)
  have hdvd : Nat.card B ∣ 2 := hb ▸ orderOf_dvd_of_pow_eq_one hbpow
  have hle := Nat.le_of_dvd (by decide : 0 < 2) hdvd
  omega

end CFSG.Assembly.Dichotomy.CentralizerContainment

namespace CFSG.LocalAnalysis.ComponentInitial
open Subgroup
open scoped commutatorElement Pointwise
variable {G : Type*} [Group G]

end CFSG.LocalAnalysis.ComponentInitial

namespace CFSG.RankThree.PartTwo.Sec15
open CFSG
open scoped Pointwise
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.LocalAnalysis.GLTheoremA.rk2_isElemAbelian_sup_zpowers {p : ℕ} {E : Subgroup G} (hE : CFSG.Assembly.IsElemAbelian p E)
    {x : G} (hxp : x ^ p = 1) (hxE : ∀ e ∈ E, e * x = x * e) :
    CFSG.Assembly.IsElemAbelian p (E ⊔ Subgroup.zpowers x) := by
  have hZc : Subgroup.zpowers x ≤ Subgroup.centralizer (E : Set G) :=
    Subgroup.zpowers_le.mpr (Subgroup.mem_centralizer_iff.mpr hxE)
  have hle : Subgroup.zpowers x ≤ Subgroup.normalizer (E : Set G) :=
    hZc.trans (Subgroup.centralizer_le_normalizer _)
  have hEE : E ≤ Subgroup.centralizer (E : Set G) :=
    Subgroup.le_centralizer_iff_isMulCommutative.mpr hE.1
  have hZZ : Subgroup.zpowers x ≤ Subgroup.centralizer (Subgroup.zpowers x : Set G) :=
    Subgroup.le_centralizer_iff_isMulCommutative.mpr inferInstance
  have hcomm : IsMulCommutative (E ⊔ Subgroup.zpowers x : Subgroup G) := by
    rw [← Subgroup.le_centralizer_iff_isMulCommutative]
    refine sup_le ?_ ?_
    · exact Subgroup.le_centralizer_iff.mpr (sup_le hEE hZc)
    · exact Subgroup.le_centralizer_iff.mpr (sup_le (Subgroup.le_centralizer_iff.mpr hZc) hZZ)
  refine ⟨hcomm, fun y hy => ?_⟩
  have hy' : y ∈ ((E : Set G) * (Subgroup.zpowers x : Set G)) := by
    rw [← Subgroup.coe_mul_of_right_le_normalizer_left E _ hle]
    exact hy
  obtain ⟨e, he, z, hz, rfl⟩ := hy'
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
  have hc : Commute e (x ^ k) := Commute.zpow_right (hxE e he) k
  rw [hc.mul_pow, hE.2 e he, one_mul, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul,
    zpow_natCast, hxp, one_zpow]

end CFSG.RankThree.PartTwo.Sec15

namespace CFSG.RankThree.PartTwo.Sec15.F153L3K.Fus

public theorem _root_.CFSG.LocalAnalysis.GLTheoremA.T266U6.tr_isElemAbelian_range {Q : Type} [Group Q] {A₀ : Subgroup Q} {H : Type} [Group H]
    (hel : CFSG.Assembly.IsElemAbelian 3 A₀) (φ : A₀ →* H) :
    CFSG.Assembly.IsElemAbelian 3 φ.range := by
  refine ⟨⟨⟨fun a b => ?_⟩⟩, ?_⟩
  · obtain ⟨x, hx⟩ := a.2
    obtain ⟨y, hy⟩ := b.2
    apply Subtype.ext
    show (a : H) * b = b * a
    rw [← hx, ← hy, ← map_mul, ← map_mul]
    congr 1
    exact hel.1.is_comm.comm x y
  · rintro _ ⟨x, rfl⟩
    rw [← map_pow]
    have : x ^ 3 = 1 := Subtype.ext (hel.2 x x.2)
    rw [this, map_one]

end CFSG.RankThree.PartTwo.Sec15.F153L3K.Fus

namespace CFSG.StandardType.Line63.H5

public theorem isQuasisimple_not_isSolvable {H : Type*} [Group H] (hH : CFSG.Assembly.IsQuasisimple H) :
    ¬ Group.IsSolvable H := by
  have : IsSimpleGroup (H ⧸ Subgroup.center H) := hH.2
  have : Nontrivial H := by
    obtain ⟨x, y, hxy⟩ := exists_pair_ne (H ⧸ Subgroup.center H)
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective y
    refine ⟨x, y, fun h => hxy ?_⟩
    rw [h]
  have : Group.IsPerfect H := ⟨hH.1⟩
  exact Group.IsPerfect.not_isSolvable H

end CFSG.StandardType.Line63.H5

namespace CFSG.RankThree.PartTwo.Sec21.Hering214Even
open CFSG.Assembly (IsElemAbelian)

public theorem evenTheta_isElemAbelian_map {A B : Type} [Group A] [Group B] {p : ℕ}
    {K : Subgroup A} (hK : IsElemAbelian p K) (f : A →* B) :
    IsElemAbelian p (K.map f) := by
  obtain ⟨hc, hp⟩ := hK
  refine ⟨?_, ?_⟩
  · have := hc
    infer_instance
  · rintro _ ⟨x, hx, rfl⟩
    rw [← map_pow, hp x hx, map_one]

end CFSG.RankThree.PartTwo.Sec21.Hering214Even

namespace CFSG.StandardType
open CFSG
open CFSG.Assembly

public lemma ggK1Sa_isElemAbelian_map {p : ℕ} {G N : Type} [Group G] [Group N]
    (f : G →* N) {H : Subgroup G} (hH : IsElemAbelian p H) :
    IsElemAbelian p (H.map f) := by
  refine ⟨⟨⟨fun a b => ?_⟩⟩, fun a ha => ?_⟩
  · obtain ⟨x, hx, hxa⟩ := Subgroup.mem_map.mp a.2
    obtain ⟨y, hy, hyb⟩ := Subgroup.mem_map.mp b.2
    apply Subtype.ext
    show (a : N) * (b : N) = (b : N) * (a : N)
    rw [← hxa, ← hyb, ← map_mul, ← map_mul]
    have hxy : x * y = y * x := congrArg Subtype.val (hH.1.is_comm.comm ⟨x, hx⟩ ⟨y, hy⟩)
    rw [hxy]
  · obtain ⟨x, hx, hxa⟩ := Subgroup.mem_map.mp ha
    rw [← hxa, ← map_pow, hH.2 x hx, map_one]

end CFSG.StandardType

namespace CFSG.RankThree.PartTwo.Sec4

public theorem card_eq_pow_of_isElemAbelian_three {H : Type} [Group H] [Finite H] {E : Subgroup H}
    (h : CFSG.Assembly.IsElemAbelian 3 E) : ∃ k : ℕ, Nat.card E = 3 ^ k := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hp : IsPGroup 3 E := fun g => ⟨1, by
    apply Subtype.ext
    simpa using h.2 g.1 g.2⟩
  exact IsPGroup.iff_card.mp hp

end CFSG.RankThree.PartTwo.Sec4

namespace CFSG.StandardType.ClassicalPosition
open CFSG.Assembly

public lemma fePSU_isSubnormal_subgroupOf_isSubnormal {G : Type} [Group G] {K H : Subgroup G}
    (h : IsSubnormal K H) : Subgroup.IsSubnormal (K.subgroupOf H) := by
  induction h with
  | refl H =>
      rw [Subgroup.subgroupOf_self]
      exact Subgroup.IsSubnormal.top
  | @step L M K hle hnorm hsub ih =>
      have hle' : L.subgroupOf K ≤ M.subgroupOf K := Subgroup.comap_mono hle
      refine Subgroup.IsSubnormal.step (L.subgroupOf K) (M.subgroupOf K) hle' ih ?_
      rw [Subgroup.normal_subgroupOf_iff hle']
      intro x g hx hg
      exact (Subgroup.normal_subgroupOf_iff hle).1 hnorm x g hx hg

end CFSG.StandardType.ClassicalPosition

namespace CFSG.StandardType.F4ExplicitPos.OrbitSelection

public theorem _root_.CFSG.StandardType.LieCore.ggLieCentOrbit_exists_noncomm_of_isQuasisimple {Q : Type*} [Group Q]
    (hQ : CFSG.Assembly.IsQuasisimple Q) : ∃ a b : Q, a * b ≠ b * a := by
  by_contra h
  push Not at h
  have hc : Subgroup.center Q = ⊤ :=
    (Subgroup.eq_top_iff' _).2 fun a => Subgroup.mem_center_iff.2 fun b => h b a
  have := hQ.2.toNontrivial
  obtain ⟨x, y, hxy⟩ := exists_pair_ne (Q ⧸ Subgroup.center Q)
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
  exact hxy (QuotientGroup.eq.2 (by rw [hc]; trivial))

end CFSG.StandardType.F4ExplicitPos.OrbitSelection

namespace CFSG.RankThree.PartTwo.Sec4.Ronan148L

public theorem _root_.CFSG.RankThree.PartTwo.Late.item1923Two_isElemAbelian_of_mulEquiv {A B : Type*} [Group A] [Group B] {H : Subgroup A}
    {K : Subgroup B} (e : H ≃* K) (hK : CFSG.Assembly.IsElemAbelian 3 K) :
    CFSG.Assembly.IsElemAbelian 3 H := by
  refine ⟨⟨⟨fun a b => e.injective ?_⟩⟩, fun x hx => ?_⟩
  · rw [map_mul, map_mul]
    exact hK.1.is_comm.comm (e a) (e b)
  · have h := hK.2 _ (e ⟨x, hx⟩).2
    have h' : e (⟨x, hx⟩ ^ 3) = 1 := by
      rw [map_pow]
      apply Subtype.ext
      rw [Subgroup.coe_pow, Subgroup.coe_one]
      exact h
    rw [map_eq_one_iff e e.injective] at h'
    exact congrArg Subtype.val h'

end CFSG.RankThree.PartTwo.Sec4.Ronan148L

namespace CFSG.RankThree.PartTwo.Sec17.PropU

public theorem pu_mem_pCoreOf_iff {p : ℕ} {G : Type*} [Group G] {H : Subgroup G} (x : ↥H) :
    (x : G) ∈ CFSG.Open.pCoreOf p H ↔ x ∈ CFSG.pCore p ↥H := by
  rw [openPCoreOf_eq_map_pCore]
  exact Subgroup.mem_map_iff_mem H.subtype_injective

end CFSG.RankThree.PartTwo.Sec17.PropU

namespace CFSG

public theorem openPCoreOf_subgroupOf (p : ℕ) {G : Type*} [Group G] (H : Subgroup G) :
    (Open.pCoreOf p H).subgroupOf H = CFSG.pCore p H := by
  rw [openPCoreOf_eq_map_pCore, Subgroup.subgroupOf,
    Subgroup.comap_map_eq_self_of_injective H.subtype_injective]

end CFSG

namespace CFSG.ComponentClassification.Asc76.L26

public theorem _root_.CFSG.ComponentClassification.AS76b.le_assemblyOddCore {X : Type*} [Group X] {N : Subgroup X} (hN : N.Normal)
    (hodd : Odd (Nat.card N)) : N ≤ CFSG.Assembly.oddCore X :=
  le_sSup ⟨hN, hodd⟩

end CFSG.ComponentClassification.Asc76.L26

namespace CFSG.LocalAnalysis.GLTheoremB.MovingAround.AltFacts4
open CFSG.Open

public theorem _root_.CFSG.StandardType.ExcFrames.isElemAbelian_comap_frame {Y Z : Type*} [Group Y] [Group Z] {p : ℕ} (f : Y →* Z)
    (hf : Function.Injective f) {E : Subgroup Z} (hE : IsElemAbelian p E) :
    IsElemAbelian p (E.comap f) := by
  refine ⟨⟨⟨fun x y => Subtype.ext (hf ?_)⟩⟩, fun x hx => hf ?_⟩
  · show f (x * y) = f (y * x)
    rw [map_mul, map_mul]
    exact congrArg Subtype.val (hE.1.is_comm.comm ⟨f x, x.2⟩ ⟨f y, y.2⟩)
  · rw [map_pow, hE.2 _ hx, map_one]

end CFSG.LocalAnalysis.GLTheoremB.MovingAround.AltFacts4

namespace CFSG.Quasithin.C2A3Orbits
open CFSG.Open
variable {G : Type} [Group G]

public theorem pCoreOf_eq_map_pCore (K : Subgroup G) :
    pCoreOf 2 K = (CFSG.pCore 2 ↥K).map K.subtype := CFSG.openPCoreOf_eq_map_pCore 2 K

end CFSG.Quasithin.C2A3Orbits

namespace CFSG.LocalAnalysis.GLTheoremA
open CFSG.Open
open scoped commutatorElement
variable {G : Type} [Group G]

end CFSG.LocalAnalysis.GLTheoremA

namespace CFSG.RankThree.GF2n.Stroth80
open Subgroup
open CFSG
open CFSG.Open
open scoped commutatorElement

public theorem recog_isElemAbelian_subgroupOf {Y : Type} [Group Y] {Gs L : Subgroup Y}
    (hLab : IsElemAbelian 2 L) : IsElemAbelian 2 (L.subgroupOf Gs) := by
  have hc : ∀ a b : ↥(L.subgroupOf Gs), a * b = b * a := by
    intro a b
    apply Subtype.ext
    apply Subtype.ext
    have h := congrArg Subtype.val
      (hLab.1.is_comm.comm (⟨((a : ↥Gs) : Y), Subgroup.mem_subgroupOf.mp a.2⟩ : ↥L)
        ⟨((b : ↥Gs) : Y), Subgroup.mem_subgroupOf.mp b.2⟩)
    simpa using h
  unfold IsElemAbelian
  refine ⟨⟨⟨hc⟩⟩, fun x hx => ?_⟩
  apply Subtype.ext
  simpa using hLab.2 _ (Subgroup.mem_subgroupOf.mp hx)

end CFSG.RankThree.GF2n.Stroth80

namespace CFSG.LocalAnalysis.GLTheoremB.MovingAround.Lemma1114
open CFSG.Open
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.LocalAnalysis.UniquenessCase.UC22.uc22main1_le_pCoreOf {Y W : Subgroup G} (hWY : W ≤ Y) (hP : IsPGroup 2 W)
    (hn : ∀ y ∈ Y, ∀ w ∈ W, y * w * y⁻¹ ∈ W) : W ≤ pCoreOf 2 Y := by
  have hWn : (W.subgroupOf Y).Normal := by
    refine ⟨fun n hn' g => ?_⟩
    rw [Subgroup.mem_subgroupOf] at hn' ⊢
    have := hn (g : G) g.2 n hn'
    simpa [Subgroup.mem_subgroupOf] using this
  have hPY : IsPGroup 2 (W.subgroupOf Y) := by
    intro x
    obtain ⟨k, hk⟩ := hP ⟨((x : Y) : G), Subgroup.mem_subgroupOf.1 x.2⟩
    exact ⟨k, Subtype.ext (Subtype.ext (by simpa using congrArg Subtype.val hk))⟩
  intro w hw
  have hwY : (⟨w, hWY hw⟩ : Y) ∈ W.subgroupOf Y := Subgroup.mem_subgroupOf.2 hw
  have hmem : W.subgroupOf Y ∈ {K : Subgroup ↥Y | K.Normal ∧ IsPGroup 2 K} := ⟨hWn, hPY⟩
  have hcore : (⟨w, hWY hw⟩ : Y) ∈ CFSG.pCore 2 ↥Y := by
    unfold CFSG.pCore
    exact le_sSup hmem hwY
  unfold pCoreOf
  exact Subgroup.mem_map.2 ⟨⟨w, hWY hw⟩, hcore, rfl⟩

end CFSG.LocalAnalysis.GLTheoremB.MovingAround.Lemma1114

namespace CFSG.LocalAnalysis.RankFourTheoremC.PEmpty
open CFSG
open CFSG.Open
open Subgroup
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.StandardType.ggLe_pCoreOf_two {K V : Subgroup G} (hVK : V ≤ K) (hn : K ≤ normalizer (V : Set G))
    (hV : IsPGroup 2 V) : V ≤ pCoreOf 2 K := by
  have : (V.subgroupOf K).Normal := (normal_subgroupOf_iff_le_normalizer hVK).mpr hn
  have hp : IsPGroup 2 (V.subgroupOf K) :=
    IsPGroup.of_equiv hV (Subgroup.subgroupOfEquivOfLe hVK).symm
  have h : V.subgroupOf K ≤ CFSG.pCore 2 ↥K := le_sSup ⟨inferInstance, hp⟩
  rw [← Subgroup.map_subgroupOf_eq_of_le hVK]
  exact Subgroup.map_mono h

end CFSG.LocalAnalysis.RankFourTheoremC.PEmpty

namespace CFSG.LocalAnalysis.UniquenessCase.UCK.K38B
open Subgroup
open CFSG.Open
variable {G : Type} [Group G] [Finite G]

public theorem _root_.CFSG.LocalAnalysis.WeakClosure81.exists_isMaxTwoLocalSubgroup_le {L : Subgroup G} (hL : IsTwoLocal L) :
    ∃ N : Subgroup G, IsMaxTwoLocalSubgroup N ∧ L ≤ N := by
  obtain ⟨N, hLN, hN⟩ := Finite.exists_le_maximal (p := IsTwoLocal) hL
  exact ⟨N, ⟨hN.1, fun K hK hNK => le_antisymm (hN.2 hK hNK) hNK⟩, hLN⟩

end CFSG.LocalAnalysis.UniquenessCase.UCK.K38B

namespace CFSG.Quasithin.Vol2.Ch10.SecA
open CFSG.Open
open scoped commutatorElement
variable {G : Type} [Group G]

public theorem _root_.CFSG.Quasithin.subgroupOf_pCoreOf_eq (K : Subgroup G) : (pCoreOf 2 K).subgroupOf K = CFSG.pCore 2 ↥K := by
  exact Subgroup.comap_map_eq_self_of_injective K.subtype_injective _

end CFSG.Quasithin.Vol2.Ch10.SecA

namespace CFSG.LocalAnalysis.GLTheoremA.H1017.Fi23Twist
open CFSG.Open
variable {G : Type} [Group G]

public theorem _root_.CFSG.LocalAnalysis.GLTheoremA.H1017.isPGroup_of_elemAbelian3' {D : Subgroup G} (hD : IsElemAbelian 3 D) : IsPGroup 3 D :=
  fun g => ⟨1, Subtype.ext (by simpa using hD.2 g g.2)⟩

end CFSG.LocalAnalysis.GLTheoremA.H1017.Fi23Twist

namespace CFSG.GH74.QTGen4.DSGen4
open CFSG.Open
open scoped commutatorElement

end CFSG.GH74.QTGen4.DSGen4

namespace CFSG.HardMathSupport.Solomon.Coordinator.ChevQ.Bal209TwoAux
open CFSG.Open
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.LocalAnalysis.UniquenessCase.PartTwo.s16c7_not_isCyclic_of_elemAbelian {p : ℕ} (hp : p.Prime) {A : Subgroup G}
    (hA : CFSG.Open.IsElemAbelian p A) (hcard : p ^ 2 ≤ Nat.card A) : ¬ IsCyclic ↥A := by
  intro hcyc
  obtain ⟨g, hg⟩ := hcyc.exists_generator
  have hord : orderOf g = Nat.card A := orderOf_eq_card_of_forall_mem_zpowers hg
  have hgp : g ^ p = 1 := Subtype.ext (by simpa using hA.2 (g : G) g.2)
  have hle : orderOf g ≤ p := Nat.le_of_dvd hp.pos (orderOf_dvd_of_pow_eq_one hgp)
  have h2 := hp.two_le
  rw [hord] at hle
  nlinarith

end CFSG.HardMathSupport.Solomon.Coordinator.ChevQ.Bal209TwoAux

namespace CFSG.HardMathSupport.Solomon.LocalBalance.Lemma54Ns
open CFSG.Open
variable {G : Type*} [Group G]

end CFSG.HardMathSupport.Solomon.LocalBalance.Lemma54Ns

namespace CFSG.RankThree.GF2n.Stroth80
open CFSG
open CFSG.Open
open scoped commutatorElement Matrix
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.LocalAnalysis.WeakClosure81.b12_TwelveSubgroup_isElemAbelian_of_le {E F : Subgroup G} (h : E ≤ F) (hF : IsElemAbelian 2 F) :
    IsElemAbelian 2 E :=
  ⟨⟨⟨fun a b => by
      apply Subtype.ext
      have := hF.1.is_comm.comm ⟨a, h a.2⟩ ⟨b, h b.2⟩
      exact congrArg (fun z : ↥F => (z : G)) this⟩⟩, fun x hx => hF.2 x (h hx)⟩

end CFSG.RankThree.GF2n.Stroth80

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo.Inputs1719.SevenFour
open CFSG.Open
open Subgroup
variable {W : Type} [CommGroup W] [Finite W]

public theorem h74_odd_card {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {E : Subgroup (MulAut W)} (hE : IsElemAbelian p E) : Odd (Nat.card E) := by
  have : Fact p.Prime := ⟨hp⟩
  have hpg : IsPGroup p E := fun y => ⟨1, Subtype.ext (by simpa using hE.2 y y.2)⟩
  obtain ⟨n, hn⟩ := (IsPGroup.iff_card (p := p)).mp hpg
  rw [hn]
  exact (hp.odd_of_ne_two hp2).pow

end CFSG.LocalAnalysis.UniquenessCase.PartTwo.Inputs1719.SevenFour

namespace CFSG.StandardType
open CFSG
open CFSG.Assembly
open CFSG.StandardType
open CFSG.RankThree.PerfectCover

public theorem kgLangCSpAux_odd_card_of_isElemAbelian {p : ℕ} {G : Type*} [Group G] [Finite G]
    (hp : p.Prime) (hp2 : p ≠ 2) {E : Subgroup G} (hE : IsElemAbelian p E) :
    Odd (Nat.card E) := by
  rw [← Nat.not_even_iff_odd]
  intro heven
  have h2 : 2 ∣ Nat.card E := even_iff_two_dvd.mp heven
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' 2 h2
  have hgp : g ^ p = 1 := Subtype.ext (hE.2 (g : G) g.2)
  have hdivp : orderOf g ∣ p := orderOf_dvd_iff_pow_eq_one.mpr hgp
  have hdiv2 : orderOf g ∣ 2 := by rw [hg]
  have hcop : Nat.Coprime 2 p := by
    have hnotdvd : ¬ p ∣ 2 := by
      intro h
      have hple : p ≤ 2 := Nat.le_of_dvd (by norm_num) h
      have hpge : 2 ≤ p := hp.two_le
      omega
    exact (hp.coprime_iff_not_dvd.mpr hnotdvd).symm
  have h1 : orderOf g = 1 := by
    have hgcd := Nat.dvd_gcd hdiv2 hdivp
    rw [Nat.coprime_iff_gcd_eq_one.mp hcop] at hgcd
    exact Nat.dvd_one.mp hgcd
  rw [h1] at hg
  omega

end CFSG.StandardType

namespace CFSG.LocalAnalysis.WeakClosure81
open CFSG.Open
open Subgroup
open scoped MatrixGroups

public theorem _root_.CFSG.OddStandard.Solomon75.exists_fourSub_of_le_card {G : Type} [Group G] [Finite G] {A : Subgroup G}
    (hA : IsElemAbelian 2 A) (h4 : 4 ≤ Nat.card A) :
    ∃ E : Subgroup G, E ≤ A ∧ IsElemAbelian 2 E ∧ Nat.card E = 4 := by
  have hA2 : IsPGroup 2 A := b12_TwelveSubgroup_isPGroup_of_isElemAbelian hA
  obtain ⟨r, hr⟩ := hA2.exists_card_eq
  have hr2 : 2 ≤ r := by
    have hle : 2 ^ 2 ≤ 2 ^ r := by
      calc 2 ^ 2 = 4 := by norm_num
        _ ≤ Nat.card A := h4
        _ = 2 ^ r := hr
    exact (Nat.pow_le_pow_iff_right (by norm_num : (1 : ℕ) < 2)).mp hle
  have hdvd : 2 ^ 2 ∣ Nat.card ↥A := by
    rw [hr]
    exact pow_dvd_pow 2 hr2
  obtain ⟨K, hK⟩ := Sylow.exists_subgroup_card_pow_prime (G := ↥A) 2 hdvd
  refine ⟨K.map A.subtype, Subgroup.map_subtype_le K,
    b12_TwelveSubgroup_isElemAbelian_of_le (Subgroup.map_subtype_le K) hA, ?_⟩
  rw [Subgroup.card_map_of_injective A.subtype_injective, hK]
  norm_num

end CFSG.LocalAnalysis.WeakClosure81

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Open
open Subgroup
open scoped commutatorElement Pointwise IsMulCommutative

public theorem s16e_core_isElemAbelian_comap {A B : Type*} [Group A] [Group B] {p : ℕ}
    {K : Subgroup B} (hK : IsElemAbelian p K) (f : A →* B) (hf : Function.Injective f) :
    IsElemAbelian p (K.comap f) := by
  constructor
  · refine IsMulCommutative.of_comm fun x y => Subtype.ext ?_
    apply hf
    show f ((x : A) * (y : A)) = f ((y : A) * (x : A))
    rw [map_mul, map_mul]
    exact congrArg Subtype.val (hK.1.is_comm.comm ⟨f x, x.2⟩ ⟨f y, y.2⟩)
  · intro x hx
    apply hf
    show f ((x : A) ^ p) = f 1
    rw [map_pow, map_one]
    exact hK.2 (f x) hx

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.GH74.QTGen4.Recog.G23

public theorem open_pCore_eq (p : ℕ) (G : Type*) [Group G] :
    CFSG.Open.pCore p G = CFSG.pCore p G :=
  rfl

end CFSG.GH74.QTGen4.Recog.G23

namespace CFSG.RankThree.PartTwo.Sec3.Sims321
open CFSG
variable {G : Type*} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.Quasithin.A38c8.mem_pCore_iff_coe' {N : Subgroup G} (z : N) :
    z ∈ CFSG.pCore 2 N ↔ (z : G) ∈ CFSG.Open.pCoreOf 2 N := by
  constructor
  · intro hz
    exact ⟨z, hz, rfl⟩
  · rintro ⟨w, hw, hwz⟩
    rwa [← Subtype.ext hwz]

end CFSG.RankThree.PartTwo.Sec3.Sims321

namespace CFSG.LocalAnalysis.GLTheoremB.MovingAround.Lemma124
open CFSG.Open
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.LocalAnalysis.GLTheoremB.MovingAround.l119_isElemAbelian_of_le {p : ℕ} {H K : Subgroup G} (hHK : H ≤ K) (hK : IsElemAbelian p K) :
    IsElemAbelian p H := by
  refine ⟨⟨⟨fun a b => ?_⟩⟩, fun x hx => hK.2 x (hHK hx)⟩
  have h2 := congrArg Subtype.val (hK.1.is_comm.comm (⟨a.1, hHK a.2⟩ : K) ⟨b.1, hHK b.2⟩)
  exact Subtype.ext h2

end CFSG.LocalAnalysis.GLTheoremB.MovingAround.Lemma124

namespace CFSG.LocalAnalysis.GLTheoremB.MovingAround.Claims126
open CFSG.Open
open scoped MatrixGroups commutatorElement

public theorem card_eq_three_pow_pRank {Y : Type} [Group Y] [Finite Y] {B : Subgroup Y}
    (hB : IsElemAbelian 3 B) : Nat.card ↥B = 3 ^ CFSG.Open.pRank 3 B := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hp : IsPGroup 3 ↥B := by
    intro x
    exact ⟨1, Subtype.ext (by simpa using hB.2 x x.2)⟩
  obtain ⟨k, hk⟩ := hp.exists_card_eq
  have hmem : k ∈ {j | ∃ E : Subgroup Y, E ≤ B ∧ IsElemAbelian 3 E ∧ Nat.card ↥E = 3 ^ j} :=
    ⟨B, le_rfl, hB, hk⟩
  have hbd : ∀ j ∈ {j | ∃ E : Subgroup Y, E ≤ B ∧ IsElemAbelian 3 E ∧ Nat.card ↥E = 3 ^ j},
      j ≤ k := by
    rintro j ⟨E, hEB, -, hE⟩
    have h1 : Nat.card ↥E ≤ Nat.card ↥B := Subgroup.card_le_of_le hEB
    rw [hE, hk] at h1
    exact (Nat.pow_le_pow_iff_right (by norm_num)).1 h1
  have hr : CFSG.Open.pRank 3 B = k := by
    unfold CFSG.Open.pRank
    exact le_antisymm (csSup_le ⟨k, hmem⟩ hbd) (le_csSup ⟨k, hbd⟩ hmem)
  rw [hr, hk]

end CFSG.LocalAnalysis.GLTheoremB.MovingAround.Claims126

namespace CFSG.LocalAnalysis.GLTheoremA.H1017
open CFSG.Open

public theorem elemAbelian_range {X Y : Type} [Group X] [Group Y] {p : ℕ} {F : Subgroup X}
    (hF : IsElemAbelian p F) (φ : F →* Y) : IsElemAbelian p φ.range := by
  refine ⟨⟨⟨fun a b => Subtype.ext ?_⟩⟩, ?_⟩
  · obtain ⟨_, x, rfl⟩ := a
    obtain ⟨_, y, rfl⟩ := b
    show φ x * φ y = φ y * φ x
    rw [← map_mul, ← map_mul]
    have := hF.1
    rw [mul_comm' x y]
  · rintro _ ⟨x, rfl⟩
    show φ x ^ p = 1
    rw [← map_pow, show x ^ p = 1 from Subtype.ext (hF.2 x x.2), map_one]

end CFSG.LocalAnalysis.GLTheoremA.H1017

namespace CFSG.EvenSporadicStandard.HNRecog.GH73

public theorem _root_.CFSG.Quasithin.H13.Lem3331.isElemAbelian_of_sq_eq_one {X : Type} [Group X] {E : Subgroup X}
    (hE : ∀ x ∈ E, x ^ 2 = 1) : CFSG.Open.IsElemAbelian 2 E := by
  refine ⟨⟨⟨fun a b => ?_⟩⟩, fun x hx => hE x hx⟩
  apply Subtype.ext
  have ha : (a : X) * a = 1 := by rw [← pow_two]; exact hE a a.2
  have hb : (b : X) * b = 1 := by rw [← pow_two]; exact hE b b.2
  have hab : ((a : X) * b) * (a * b) = 1 := by
    rw [← pow_two]; exact hE (a * b) (mul_mem a.2 b.2)
  have h1 : ((a : X) * b)⁻¹ = (a : X) * b := inv_eq_of_mul_eq_one_right hab
  rw [mul_inv_rev, inv_eq_of_mul_eq_one_right ha, inv_eq_of_mul_eq_one_right hb] at h1
  exact h1.symm

end CFSG.EvenSporadicStandard.HNRecog.GH73

namespace CFSG.StandardType.RootPlaneA

public theorem false_of_isQuasisimple_of_comm {G : Type*} [Group G] {J : Subgroup G}
    (hJ : CFSG.Assembly.IsQuasisimple J) (hc : ∀ a ∈ J, ∀ b ∈ J, a * b = b * a) : False := by
  obtain ⟨-, hs⟩ := hJ
  have htop : Subgroup.center ↥J = ⊤ := by
    rw [eq_top_iff]
    intro z _
    rw [Subgroup.mem_center_iff]
    intro g
    exact Subtype.ext (hc _ g.2 _ z.2)
  have := hs.toNontrivial
  obtain ⟨a, b, hab⟩ := exists_pair_ne (↥J ⧸ Subgroup.center ↥J)
  apply hab
  induction a using QuotientGroup.induction_on with
  | H a =>
    induction b using QuotientGroup.induction_on with
    | H b =>
      rw [QuotientGroup.eq, htop]
      exact Subgroup.mem_top _

end CFSG.StandardType.RootPlaneA

namespace CFSG.Quasithin.SimsF5
open CFSG.Open (IsElemAbelian)
variable {G : Type} [Group G]

public theorem atElem_sq {B : Subgroup G} (h : IsElemAbelian 2 B) : ∀ a ∈ B, a * a = 1 :=
  fun a ha => by
    rw [← pow_two]
    exact h.2 a ha

end CFSG.Quasithin.SimsF5

namespace CFSG.LinearGroups

public lemma _root_.CFSG.StandardType.ltqSl_isElemAbelian_map {X Y : Type*} [Group X] [Group Y] {p : ℕ}
    {E : Subgroup X} (f : X →* Y) (hE : CFSG.Open.IsElemAbelian p E) :
    CFSG.Open.IsElemAbelian p (E.map f) := by
  constructor
  · refine IsMulCommutative.of_comm fun a b => ?_
    obtain ⟨x, hx, hfx⟩ := Subgroup.mem_map.mp a.2
    obtain ⟨y, hy, hfy⟩ := Subgroup.mem_map.mp b.2
    apply Subtype.ext
    show a.1 * b.1 = b.1 * a.1
    rw [← hfx, ← hfy, ← map_mul, ← map_mul]
    exact congrArg f (congrArg Subtype.val (hE.1.is_comm.comm ⟨x, hx⟩ ⟨y, hy⟩))
  · intro a ha
    obtain ⟨x, hx, hfx⟩ := Subgroup.mem_map.mp ha
    rw [← hfx, ← map_pow, hE.2 x hx, map_one]

end CFSG.LinearGroups

namespace CFSG.LocalAnalysis.RankThreeUC.ProofSupport.ClauseBLayerAction

public theorem pRank_bot_eq {G : Type} [Group G] [Finite G] {p : ℕ} (hp : p.Prime) :
    CFSG.Open.pRank p (⊥ : Subgroup G) = 0 := by
  unfold CFSG.Open.pRank
  apply Nat.le_zero.mp
  apply csSup_le'
  rintro k ⟨E, hE, -, hc⟩
  have : E = ⊥ := le_bot_iff.mp hE
  subst this
  rw [Subgroup.card_bot] at hc
  have : p ^ k = p ^ 0 := by rw [← hc]; simp
  exact (Nat.pow_right_injective hp.two_le this).le

end CFSG.LocalAnalysis.RankThreeUC.ProofSupport.ClauseBLayerAction

namespace CFSG.LocalAnalysis.RankThreeTheoremC.RankOneCent
open CFSG.Open

public theorem _root_.CFSG.StandardType.ggIE_isElemAbelian_map {p : ℕ} {X Z : Type*} [Group X] [Group Z] (f : X →* Z)
    {E : Subgroup X} (hE : IsElemAbelian p E) : IsElemAbelian p (E.map f) := by
  obtain ⟨hc, hpow⟩ := hE
  refine ⟨⟨⟨fun a b => ?_⟩⟩, fun y hy => ?_⟩
  · obtain ⟨a', ha', ha⟩ := Subgroup.mem_map.mp a.2
    obtain ⟨b', hb', hb⟩ := Subgroup.mem_map.mp b.2
    apply Subtype.ext
    change (a : Z) * b = b * a
    rw [← ha, ← hb, ← map_mul, ← map_mul]
    congr 1
    exact congrArg Subtype.val (hc.is_comm.comm ⟨a', ha'⟩ ⟨b', hb'⟩)
  · obtain ⟨y', hy', rfl⟩ := Subgroup.mem_map.mp hy
    rw [← map_pow, hpow y' hy', map_one]

end CFSG.LocalAnalysis.RankThreeTheoremC.RankOneCent

namespace CFSG.LocalAnalysis.GLTheoremA
open CFSG.Open
variable {Y : Type} [Group Y]

public theorem _root_.CFSG.LocalAnalysis.RankThreeUC.Section5.uc59_pCoreOf_le (p : ℕ) (M : Subgroup Y) : pCoreOf p M ≤ M :=
  Subgroup.map_subtype_le _

end CFSG.LocalAnalysis.GLTheoremA

namespace CFSG.LocalAnalysis.GLTheoremB.Prop95Iv
open CFSG.Open
open scoped commutatorElement
variable {X : Type} [Group X] [Finite X]

end CFSG.LocalAnalysis.GLTheoremB.Prop95Iv

namespace CFSG.RankThree.PartTwo.Late
open CFSG
variable {G : Type} [Group G] [Finite G] {K : Subgroup G}

omit [Finite G] in
public theorem _root_.CFSG.RankThree.PartTwo.Late.b8_mem_pCore_subtype_iff {K : Subgroup G} {x : G} (hx : x ∈ K) :
    (⟨x, hx⟩ : K) ∈ CFSG.pCore 2 K ↔ x ∈ CFSG.Open.pCoreOf 2 K := by
  unfold CFSG.Open.pCoreOf
  constructor
  · intro hmem
    exact Subgroup.mem_map_of_mem K.subtype hmem
  · intro hmem
    obtain ⟨y, hy, hyx⟩ := Subgroup.mem_map.mp hmem
    have hyeq : y = ⟨x, hx⟩ := Subtype.ext hyx
    rw [← hyeq]
    exact hy

end CFSG.RankThree.PartTwo.Late

namespace CFSG.GH74.QTGen4.DSGen4.DSBJZ2
open CFSG.Open
open scoped commutatorElement
variable {G : Type} [Group G]

public theorem _root_.CFSG.RankThree.PartTwo.Sec15.mem_pCoreOf_iff1523 {L : Subgroup G} (g : ↥L) :
    (g : G) ∈ pCoreOf 2 L ↔ g ∈ CFSG.Open.pCore 2 ↥L := by
  constructor
  · intro hg
    obtain ⟨y, hy, hyg⟩ := Subgroup.mem_map.mp hg
    have hyg' : y = g := Subtype.ext hyg
    exact hyg' ▸ hy
  · intro hg
    exact Subgroup.mem_map_of_mem _ hg

end CFSG.GH74.QTGen4.DSGen4.DSBJZ2

namespace CFSG.StandardType
open CFSG
open CFSG.Assembly
variable {L' : Type} [Group L']

public theorem _root_.CFSG.StandardType.SecFiveL1Odd.commutator_self_of_isComponentOf {C N : Subgroup L'} (hN : IsComponentOf N C) :
    ⁅N, N⁆ = N :=
  Subgroup.isPerfect_iff.mp (⟨hN.2.2.1⟩ : Group.IsPerfect ↥N)

end CFSG.StandardType

namespace CFSG.LocalAnalysis.RankThreeTheoremC.TenNineOneThree
open CFSG.Open
open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.LocalAnalysis.RankThreeTheoremC.glue618_isElemAbelian_subgroupOf {A Q' : Subgroup G} (hA : IsElemAbelian 3 A) :
    IsElemAbelian 3 (A.subgroupOf Q') := by
  have := hA.1
  refine ⟨⟨⟨fun a b => ?_⟩⟩, fun x hx => ?_⟩
  · have h := congrArg Subtype.val
      (mul_comm' (⟨((a : Q') : G), a.2⟩ : A) ⟨((b : Q') : G), b.2⟩)
    exact Subtype.ext (Subtype.ext (by simpa using h))
  · apply Subtype.ext
    simpa using hA.2 _ (Subgroup.mem_subgroupOf.mp hx)

end CFSG.LocalAnalysis.RankThreeTheoremC.TenNineOneThree

namespace CFSG.RankThree.PartTwo.Sec21.Hering214
open CFSG.Assembly (IsElemAbelian)
open Subgroup
open scoped commutatorElement
variable {Y : Type} [Group Y]

public theorem isElemAbelian_closure_of_comm_sq {S : Set Y} (hcomm : ∀ a ∈ S, ∀ b ∈ S, a * b = b * a)
    (hsq : ∀ a ∈ S, a * a = 1) : IsElemAbelian 2 (closure S) := by
  have h1 : ∀ a ∈ S, ∀ b ∈ closure S, a * b = b * a := by
    intro a ha b hb
    have hle : closure S ≤ Subgroup.centralizer {a} := by
      rw [Subgroup.closure_le]
      intro s hs
      rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff]
      intro h hh
      rw [Set.mem_singleton_iff] at hh
      rw [hh]
      exact hcomm a ha s hs
    exact (Subgroup.mem_centralizer_iff.mp (hle hb)) a (Set.mem_singleton a)
  have hcm : ∀ a ∈ closure S, ∀ b ∈ closure S, a * b = b * a := by
    intro a ha b hb
    have hle : closure S ≤ Subgroup.centralizer {b} := by
      rw [Subgroup.closure_le]
      intro s hs
      rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff]
      intro h hh
      rw [Set.mem_singleton_iff] at hh
      rw [hh]
      exact (h1 s hs b hb).symm
    exact ((Subgroup.mem_centralizer_iff.mp (hle ha)) b (Set.mem_singleton b)).symm
  refine LocalAnalysis.GLTheoremA.elemAbelian_of_comm_exp hcm (fun x hx => ?_)
  induction hx using Subgroup.closure_induction with
  | mem a ha => rw [pow_two]; exact hsq a ha
  | one => simp
  | mul a b ha hb iha ihb =>
    rw [(show Commute a b from hcm a ha b hb).mul_pow, iha, ihb, one_mul]
  | inv a ha iha => rw [inv_pow, iha, inv_one]

end CFSG.RankThree.PartTwo.Sec21.Hering214

namespace CFSG.LocalAnalysis.GLTheoremA.H1017
open CFSG.Open
open CFSG.LocalAnalysis.GLTheoremA

public theorem isElemAbelian_map_subtype {X : Type} [Group X] {p : ℕ} {C : Subgroup X} {E : Subgroup C}
    (hE : IsElemAbelian p E) : IsElemAbelian p (E.map C.subtype) := by
  refine ⟨⟨⟨fun a b => Subtype.ext ?_⟩⟩, ?_⟩
  · obtain ⟨_, x, hx, rfl⟩ := a
    obtain ⟨_, y, hy, rfl⟩ := b
    show (x : X) * y = y * x
    exact congrArg Subtype.val (RankThreeUC.S15.tiPair_comm hE hx hy)
  · rintro _ ⟨x, hx, rfl⟩
    show (x : X) ^ p = 1
    exact congrArg Subtype.val (hE.2 x hx)

end CFSG.LocalAnalysis.GLTheoremA.H1017

namespace CFSG.Assembly.Dichotomy

public theorem oddCore_eq_pPrimeCore (X : Type*) [Group X] :
    Assembly.oddCore X = CFSG.pPrimeCore 2 X := by
  unfold Assembly.oddCore CFSG.pPrimeCore
  congr 1
  ext N
  simp [Nat.coprime_two_left]

end CFSG.Assembly.Dichotomy

namespace CFSG.RankThree.PartTwo.Sec8.Item82OneProof
open CFSG
variable {G : Type*} [Group G]

public theorem isElemAbelian_sup_zpowers {A : Subgroup G} (hA : CFSG.Assembly.IsElemAbelian 3 A)
    {y : G} (hy3 : y ^ 3 = 1) (hyA : ∀ x ∈ A, x * y = y * x) :
    CFSG.Assembly.IsElemAbelian 3 (A ⊔ Subgroup.zpowers y) := by
  have hcomm : ∀ x ∈ A, ∀ x' ∈ A, x * x' = x' * x := fun x hx x' hx' =>
    congrArg Subtype.val (hA.1.is_comm.comm ⟨x, hx⟩ ⟨x', hx'⟩)
  have hle : A ≤ Subgroup.centralizer (Subgroup.zpowers y : Set G) := by
    intro x hx
    rw [Subgroup.mem_centralizer_iff]
    intro z hz
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
    exact ((Commute.zpow_left (hyA x hx).symm k)).eq
  have hyN : Subgroup.zpowers y ≤ Subgroup.normalizer (A : Set G) := by
    rw [Subgroup.zpowers_le]
    refine Subgroup.centralizer_le_normalizer _ (Subgroup.mem_centralizer_iff.mpr ?_)
    intro x hx
    exact hyA x hx
  have hpair : ∀ z ∈ A ⊔ Subgroup.zpowers y, ∃ x ∈ A, ∃ k : ℤ, z = x * y ^ k := by
    intro z hz
    rw [sup_comm, ← SetLike.mem_coe,
      Subgroup.coe_mul_of_left_le_normalizer_right (Subgroup.zpowers y) A hyN] at hz
    obtain ⟨w, hw, x, hx, rfl⟩ := hz
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hw
    exact ⟨x, hx, k, ((Commute.zpow_left (hyA x hx).symm k)).eq⟩
  have hcomm' : ∀ z ∈ A ⊔ Subgroup.zpowers y, ∀ z' ∈ A ⊔ Subgroup.zpowers y, z * z' = z' * z := by
    intro z hz z' hz'
    obtain ⟨x, hx, k, rfl⟩ := hpair z hz
    obtain ⟨x', hx', k', rfl⟩ := hpair z' hz'
    have h1 : Commute x x' := hcomm x hx x' hx'
    have h2 : Commute x (y ^ k') := (Commute.zpow_right (hyA x hx) k')
    have h3 : Commute (y ^ k) x' := (Commute.zpow_left (hyA x' hx').symm k)
    have h4 : Commute (y ^ k) (y ^ k') := Commute.zpow_zpow_self y k k'
    exact ((h1.mul_right h2).mul_left (h3.mul_right h4)).eq
  refine ⟨⟨⟨fun z z' => Subtype.ext (hcomm' z z.2 z' z'.2)⟩⟩, fun z hz => ?_⟩
  obtain ⟨x, hx, k, rfl⟩ := hpair z hz
  have hc : Commute x (y ^ k) := Commute.zpow_right (hyA x hx) k
  rw [hc.mul_pow, hA.2 x hx, one_mul, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul,
    zpow_natCast, hy3, one_zpow]

end CFSG.RankThree.PartTwo.Sec8.Item82OneProof

namespace CFSG.RankThree.PartTwo.Sec13
open CFSG
open scoped commutatorElement
variable {X : Type*} [Group X]

public theorem _root_.CFSG.RankThree.PartTwo.Sec12.Hering129C.isElemAbelian_zpowers_sup_three {x y : X} (hx : x ^ 3 = 1) (hy : y ^ 3 = 1)
    (hxy : x * y = y * x) :
    CFSG.Assembly.IsElemAbelian 3 (Subgroup.zpowers x ⊔ Subgroup.zpowers y) := by
  have hn : Subgroup.zpowers x ≤ Subgroup.normalizer (Subgroup.zpowers y : Set X) := by
    rw [Subgroup.zpowers_le]
    refine Subgroup.centralizer_le_normalizer _ (Subgroup.mem_centralizer_iff.mpr ?_)
    intro z hz
    obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
    exact (Commute.zpow_left (show Commute y x from hxy.symm) j)
  have hdec : ∀ z ∈ Subgroup.zpowers x ⊔ Subgroup.zpowers y, ∃ i j : ℤ, x ^ i * y ^ j = z := by
    intro z hz
    have hz' : z ∈ ((Subgroup.zpowers x ⊔ Subgroup.zpowers y : Subgroup X) : Set X) := hz
    rw [Subgroup.coe_mul_of_left_le_normalizer_right _ _ hn] at hz'
    obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_mul.mp hz'
    obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp ha
    obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hb
    exact ⟨i, j, rfl⟩
  have hc : Commute x y := hxy
  refine ⟨⟨⟨fun a b => ?_⟩⟩, fun z hz => ?_⟩
  · obtain ⟨i, j, hij⟩ := hdec a a.2
    obtain ⟨k, l, hkl⟩ := hdec b b.2
    apply Subtype.ext
    simp only [Subgroup.coe_mul]
    rw [← hij, ← hkl]
    exact (Commute.mul_left (Commute.mul_right (Commute.zpow_zpow_self x i k)
      (hc.zpow_zpow i l)) (Commute.mul_right (hc.zpow_zpow k j).symm
        (Commute.zpow_zpow_self y j l))).eq
  · obtain ⟨i, j, rfl⟩ := hdec z hz
    rw [((hc.zpow_zpow i j).mul_pow 3), ← zpow_natCast, ← zpow_natCast (y ^ j), ← _root_.zpow_mul,
      ← _root_.zpow_mul, mul_comm, _root_.zpow_mul, mul_comm (j : ℤ), _root_.zpow_mul,
      zpow_natCast, zpow_natCast, hx, hy, _root_.one_zpow, _root_.one_zpow, one_mul]

end CFSG.RankThree.PartTwo.Sec13

namespace CFSG.LocalAnalysis.GLTheoremB.MovingAround.Inputs2711e
open CFSG.Open
open CFSG.LocalAnalysis.GLTheoremA
variable {p : ℕ}

public theorem isElemAbelian_sup_of_forall_commute {G : Type} [Group G] {H K : Subgroup G}
    (hH : IsElemAbelian p H) (hK : IsElemAbelian p K) (hc : ∀ a ∈ H, ∀ b ∈ K, a * b = b * a) :
    IsElemAbelian p (H ⊔ K) := by
  have hcomm : ∀ a ∈ (H : Set G) ∪ K, ∀ b ∈ (H : Set G) ∪ K, a * b = b * a := by
    rintro a (ha | ha) b (hb | hb)
    · exact RankThreeUC.S15.tiPair_comm hH ha hb
    · exact hc a ha b hb
    · exact (hc b hb a ha).symm
    · exact RankThreeUC.S15.tiPair_comm hK ha hb
  have hsup : H ⊔ K = Subgroup.closure ((H : Set G) ∪ K) := by
    rw [Subgroup.closure_union, Subgroup.closure_eq, Subgroup.closure_eq]
  have hmc : IsMulCommutative (Subgroup.closure ((H : Set G) ∪ K)) :=
    Subgroup.isMulCommutative_closure (fun a ha b hb _ => hcomm a ha b hb)
  have hab : ∀ a ∈ Subgroup.closure ((H : Set G) ∪ K), ∀ b ∈ Subgroup.closure ((H : Set G) ∪ K),
      a * b = b * a := fun a ha b hb =>
    congrArg Subtype.val (mul_comm' (⟨a, ha⟩ : Subgroup.closure ((H : Set G) ∪ K)) ⟨b, hb⟩)
  rw [hsup]
  refine ⟨hmc, fun a ha => ?_⟩
  induction ha using Subgroup.closure_induction with
  | mem _ h =>
    rcases h with h | h
    · exact hH.2 _ h
    · exact hK.2 _ h
  | one => exact one_pow p
  | mul a b ha hb h₁ h₂ => rw [(show Commute a b from hab a ha b hb).mul_pow, h₁, h₂, one_mul]
  | inv a _ h => rw [inv_pow, h, inv_one]

end CFSG.LocalAnalysis.GLTheoremB.MovingAround.Inputs2711e

namespace CFSG.RankThree.PartTwo.Sec15.Push153
open CFSG
open CFSG.RankThree.PartTwo
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem mem_pCore_iff_mem_pCoreOf {p : ℕ} {K : Subgroup G} (x : K) :
    x ∈ CFSG.pCore p K ↔ (x : G) ∈ CFSG.Open.pCoreOf p K := (Sec17.PropU.pu_mem_pCoreOf_iff x).symm

end CFSG.RankThree.PartTwo.Sec15.Push153

namespace CFSG.RankThree.PartTwo.Sec21.Item211Res2Proof
open CFSG
open CFSG.RankThree
open CFSG.RankThree.PartTwo
open CFSG.Assembly (IsElemAbelian)
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem le_centralizer_of_mem {A : Subgroup G} {c : G} (hA : IsElemAbelian 3 A) (hcA : c ∈ A) :
    A ≤ Subgroup.centralizer ({c} : Set G) := fun y hy =>
  Subgroup.mem_centralizer_singleton_iff.mpr
    (congrArg Subtype.val (hA.1.is_comm.comm ⟨y, hy⟩ ⟨c, hcA⟩))

end CFSG.RankThree.PartTwo.Sec21.Item211Res2Proof

namespace CFSG.RankThree.PartTwo.Sec4.Item434SporE81
open CFSG.Assembly (IsElemAbelian)

public theorem isElemAbelian_closure_of_comm {Y : Type*} [Group Y] {S : Set Y}
    (hc : ∀ x ∈ S, ∀ y ∈ S, Commute x y) (h3 : ∀ x ∈ S, x ^ 3 = 1) :
    IsElemAbelian 3 (Subgroup.closure S) := by
  have hcomm : IsMulCommutative (Subgroup.closure S) :=
    Subgroup.isMulCommutative_closure fun x hx y hy _ => hc x hx y hy
  refine ⟨hcomm, fun x hx => ?_⟩
  induction hx using Subgroup.closure_induction with
  | mem x hx => exact h3 x hx
  | one => exact one_pow 3
  | mul x y hx hy ihx ihy =>
    have hxy : Commute x y := by
      have := hcomm.is_comm.comm ⟨x, hx⟩ ⟨y, hy⟩
      exact congrArg Subtype.val this
    rw [hxy.mul_pow, ihx, ihy, one_mul]
  | inv x hx ihx => rw [inv_pow, ihx, inv_one]

end CFSG.RankThree.PartTwo.Sec4.Item434SporE81

namespace CFSG.LocalAnalysis.GLTheoremA.I142
open CFSG.Open
open scoped commutatorElement

public theorem isElemAbelian_map_of {X Y : Type} [Group X] [Group Y] {p : ℕ} {A : Subgroup X}
    (f : X →* Y) (hA : IsElemAbelian p A) : IsElemAbelian p (A.map f) := by
  refine ⟨⟨⟨fun a b => Subtype.ext ?_⟩⟩, fun y hy => ?_⟩
  · obtain ⟨x, hx, hxa⟩ := Subgroup.mem_map.1 a.2
    obtain ⟨z, hz, hzb⟩ := Subgroup.mem_map.1 b.2
    show (a : Y) * (b : Y) = (b : Y) * (a : Y)
    rw [← hxa, ← hzb, ← map_mul, ← map_mul, RankThreeUC.S15.tiPair_comm hA hx hz]
  · obtain ⟨x, hx, hxy⟩ := Subgroup.mem_map.1 hy
    rw [← hxy, ← map_pow, hA.2 x hx, map_one]

end CFSG.LocalAnalysis.GLTheoremA.I142

namespace CFSG.RankThree.PartTwo.Sec18
open CFSG
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.StandardType.NbrGraphD4Small.isElemAbelian_of_le {E B : Subgroup G} (hB : CFSG.Assembly.IsElemAbelian 3 B)
    (hEB : E ≤ B) : CFSG.Assembly.IsElemAbelian 3 E := by
  refine ⟨⟨⟨fun a b => Subtype.ext ?_⟩⟩, fun y hy => hB.2 y (hEB hy)⟩
  have h := hB.1.is_comm.comm ⟨a, hEB a.2⟩ ⟨b, hEB b.2⟩
  have h2 : (a : G) * b = b * a := congrArg Subtype.val h
  exact h2

end CFSG.RankThree.PartTwo.Sec18
