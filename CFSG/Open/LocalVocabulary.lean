module

public import Mathlib
public import CFSG.GroupTheory.PCore.Construction

public section

namespace CFSG.Open

export CFSG (pCore)

@[expose] def IsElemAbelian (p : ℕ) {G : Type*} [Group G] (E : Subgroup G) : Prop :=
  IsMulCommutative E ∧ ∀ x ∈ E, x ^ p = 1

@[expose] noncomputable def pRank (p : ℕ) {G : Type*} [Group G] [Finite G] (H : Subgroup G) : ℕ :=
  sSup {k | ∃ E : Subgroup G, E ≤ H ∧ IsElemAbelian p E ∧ Nat.card E = p ^ k}

@[expose] noncomputable def twoRank (G : Type*) [Group G] [Finite G] : ℕ := pRank 2 (⊤ : Subgroup G)

@[expose] def IsTwoLocal {G : Type*} [Group G] (H : Subgroup G) : Prop :=
  ∃ P : Subgroup G, P ≠ ⊥ ∧ IsPGroup 2 P ∧ H = Subgroup.normalizer (P : Set G)

@[expose] def IsMaxTwoLocalSubgroup {G : Type*} [Group G] (M : Subgroup G) : Prop :=
  IsTwoLocal M ∧ ∀ H : Subgroup G, IsTwoLocal H → M ≤ H → H = M

@[expose] def pCoreOf (p : ℕ) {G : Type*} [Group G] (H : Subgroup G) : Subgroup G :=
  (pCore p H).map H.subtype

@[expose] def relPPrimeCore (p : ℕ) {G : Type*} [Group G] (H : Subgroup G) : Subgroup G :=
  sSup {N | N ≤ H ∧ (N.subgroupOf H).Normal ∧ Nat.Coprime p (Nat.card N)}

@[expose] def IsCharTwoType (G : Type*) [Group G] : Prop :=
  ∀ H : Subgroup G, IsTwoLocal H →
    H ⊓ Subgroup.centralizer (pCoreOf 2 H : Set G) ≤ pCoreOf 2 H

@[expose] noncomputable def evenRank (G : Type*) [Group G] [Finite G] : ℕ :=
  sSup {k | ∃ (p : ℕ) (H : Subgroup G), p.Prime ∧ p ≠ 2 ∧ IsTwoLocal H ∧ pRank p H = k}

@[expose] noncomputable def twoLocalPrimeRank (p : ℕ) (G : Type*) [Group G] [Finite G] : ℕ :=
  sSup {k | ∃ H : Subgroup G, IsTwoLocal H ∧ pRank p H = k}

end CFSG.Open

end

namespace CFSG

public theorem quaternionGroup_two_sq_eq_one :
    ∀ x : QuaternionGroup 2, x ^ 2 = 1 → x = 1 ∨ x = QuaternionGroup.a 2 := by
  decide

end CFSG

namespace CFSG.Open
variable {G : Type*} [Group G] {p : ℕ}

public theorem _root_.CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8.isElemAbelian_bot_aux (p : ℕ) : IsElemAbelian p (⊥ : Subgroup G) :=
  ⟨⟨⟨fun a b => Subtype.ext (by
      rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.mem_bot.1 a.2, Subgroup.mem_bot.1 b.2])⟩⟩,
    fun x hx => by rw [Subgroup.mem_bot.1 hx, one_pow]⟩

end CFSG.Open

namespace CFSG.StandardType.GGSFCore
open CFSG.Open
open scoped IsMulCommutative
variable {A : Type*} [Group A] {p : ℕ}

public theorem _root_.CFSG.LocalAnalysis.GLTheoremB.isPGroup_of_isElemAbelian' {E : Subgroup A} (hE : IsElemAbelian p E) : IsPGroup p E := by
  intro g
  refine ⟨1, Subtype.ext ?_⟩
  simpa using hE.2 (g : A) g.2

end CFSG.StandardType.GGSFCore

namespace CFSG.Quasithin.G92
open CFSG.Open

end CFSG.Quasithin.G92

namespace CFSG.AGLEmbedding.A15Local
open CFSG.Open
open CFSG.Open

public theorem _root_.CFSG.HardMathSupport.Solomon.Coordinator.i227ug_isElemAbelian_of_comm_pow {G : Type*} [Group G] {p : ℕ} {E : Subgroup G}
    (hc : ∀ x ∈ E, ∀ y ∈ E, x * y = y * x) (hp : ∀ x ∈ E, x ^ p = 1) : IsElemAbelian p E :=
  ⟨⟨⟨fun a b => Subtype.ext (hc a a.2 b b.2)⟩⟩, hp⟩

end CFSG.AGLEmbedding.A15Local

namespace CFSG.LocalAnalysis.RankThreeTheoremC.A6.PSp43

public theorem _root_.CFSG.RankThree.PartTwo.Late.b8_comm_of_isElemAbelian {G : Type*} [Group G] {p : ℕ} {A : Subgroup G}
    (hA : CFSG.Open.IsElemAbelian p A) : ∀ x ∈ A, ∀ y ∈ A, x * y = y * x := by
  intro x hx y hy
  have := (isMulCommutative_iff.1 hA.1) ⟨x, hx⟩ ⟨y, hy⟩
  exact congrArg Subtype.val this

end CFSG.LocalAnalysis.RankThreeTheoremC.A6.PSp43

namespace CFSG.RankThree.S4Free.Stell
open Subgroup
open scoped Pointwise
variable {H : Type*} [Group H]

public theorem _root_.CFSG.StandardType.a8nr_comm_of_mem {p : ℕ} {E : Subgroup H} (hE : CFSG.Open.IsElemAbelian p E) {a b : H}
    (ha : a ∈ E) (hb : b ∈ E) : a * b = b * a :=
  congrArg Subtype.val (hE.1.is_comm.comm ⟨a, ha⟩ ⟨b, hb⟩)

end CFSG.RankThree.S4Free.Stell

namespace CFSG.Open
variable {G : Type*} [Group G] {p : ℕ}

public theorem IsElemAbelian.closure_of_commute {s : Set G} (hc : ∀ a ∈ s, ∀ b ∈ s, a * b = b * a)
    (hp : ∀ a ∈ s, a ^ p = 1) : IsElemAbelian p (Subgroup.closure s) := by
  have hcomm : Subgroup.closure s ≤ Subgroup.centralizer (Subgroup.closure s : Set G) := by
    rw [Subgroup.centralizer_closure]
    refine (Subgroup.closure_le _).2 fun a ha => ?_
    rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff]
    exact fun b hb => hc b hb a ha
  have hall : ∀ g ∈ Subgroup.closure s, g ^ p = 1 := by
    intro g hg
    induction hg using Subgroup.closure_induction with
    | mem a ha => exact hp a ha
    | one => simp
    | mul a b ha hb iha ihb =>
        have hab : a * b = b * a := Subgroup.mem_centralizer_iff.1 (hcomm hb) a ha
        rw [Commute.mul_pow hab, iha, ihb, one_mul]
    | inv a ha iha => simp [inv_pow, iha]
  refine ⟨⟨⟨fun a b => Subtype.ext ?_⟩⟩, fun x hx => hall x hx⟩
  exact Subgroup.mem_centralizer_iff.1 (hcomm b.2) a a.2

end CFSG.Open

namespace CFSG.HardMathSupport.Solomon.LocalBalance.Lemma513Ns
open CFSG.Open
open scoped LinearAlgebra.Projectivization
universe u
variable {G : Type u} [Group G]

public theorem isElemAbelian_sup_comm {p : ℕ} {A B : Subgroup G} (hA : IsElemAbelian p A)
    (hB : IsElemAbelian p B) (hAB : ∀ a ∈ A, ∀ b ∈ B, a * b = b * a) :
    IsElemAbelian p (A ⊔ B) := by
  have hAc : ∀ x ∈ A, ∀ y ∈ A, x * y = y * x := fun x hx y hy =>
    congrArg Subtype.val (hA.1.is_comm.comm ⟨x, hx⟩ ⟨y, hy⟩)
  have hBc : ∀ x ∈ B, ∀ y ∈ B, x * y = y * x := fun x hx y hy =>
    congrArg Subtype.val (hB.1.is_comm.comm ⟨x, hx⟩ ⟨y, hy⟩)
  have hcomm : ∀ x ∈ (A : Set G) ∪ (B : Set G), ∀ y ∈ (A : Set G) ∪ (B : Set G),
      x ≠ y → Commute x y := by
    rintro x (hx | hx) y (hy | hy) _
    · exact hAc x hx y hy
    · exact hAB x hx y hy
    · exact (hAB y hy x hx).symm
    · exact hBc x hx y hy
  have hsup : A ⊔ B = Subgroup.closure ((A : Set G) ∪ (B : Set G)) := Subgroup.sup_eq_closure A B
  have hc : IsMulCommutative ↥(A ⊔ B) := by
    rw [hsup]
    exact Subgroup.isMulCommutative_closure (fun x hx y hy hxy => hcomm x hx y hy hxy)
  refine ⟨hc, fun x hx => ?_⟩
  rw [hsup] at hx
  induction hx using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with hx | hx
    · exact hA.2 x hx
    · exact hB.2 x hx
  | one => simp
  | mul x y hx hy hx' hy' =>
    have hxy : Commute x y := by
      have := hc.is_comm.comm ⟨x, by rw [hsup]; exact hx⟩ ⟨y, by rw [hsup]; exact hy⟩
      exact congrArg Subtype.val this
    rw [hxy.mul_pow, hx', hy', one_mul]
  | inv x hx hx' => rw [inv_pow, hx', inv_one]

end CFSG.HardMathSupport.Solomon.LocalBalance.Lemma513Ns

namespace CFSG.ASVolI
open CFSG.Open

public theorem burnsideF4nB_le_pCoreOf {E : Type} [Group E] {Q P : Subgroup E} (hQP : Q ≤ P)
    (hN : P ≤ Subgroup.normalizer (Q : Set E)) (hQ : IsPGroup 2 Q) : Q ≤ pCoreOf 2 P := by
  have hn : (Q.subgroupOf P).Normal :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer hQP).mpr hN
  have h1 : Q.subgroupOf P ≤ CFSG.pCore 2 ↥P := le_sSup ⟨hn, hQ.comap_subtype⟩
  have h2 := Subgroup.map_mono (f := P.subtype) h1
  rwa [Subgroup.map_subgroupOf_eq_of_le hQP] at h2

end CFSG.ASVolI

namespace CFSG.RankThree.PartTwo.Sec15.LiebeckY4.Gen

end CFSG.RankThree.PartTwo.Sec15.LiebeckY4.Gen

namespace CFSG.EvenSporadicStandard.HNRecog.GH73

end CFSG.EvenSporadicStandard.HNRecog.GH73

namespace CFSG.OddStandard.SmallF3.Omega

public theorem sec8cj_isElemAbelian_map {G : Type} [Group G] (φe : G ≃* G)
    {E : Subgroup G} (hE : CFSG.Open.IsElemAbelian 2 E) :
    CFSG.Open.IsElemAbelian 2 (E.map φe.toMonoidHom) := by
  have : IsMulCommutative E := hE.1
  refine ⟨inferInstance, ?_⟩
  rintro x hx
  obtain ⟨e, he, rfl⟩ := hx
  rw [← map_pow, hE.2 e he, map_one]

end CFSG.OddStandard.SmallF3.Omega

namespace CFSG.RankThree.PartTwo.Sec18.Item187Proof
open scoped commutatorElement
open CFSG
variable {G : Type} [Group G] [Finite G]

end CFSG.RankThree.PartTwo.Sec18.Item187Proof

namespace CFSG

public theorem openPCoreOf_le (p : ℕ) {G : Type*} [Group G] (H : Subgroup G) : Open.pCoreOf p H ≤ H :=
  Subgroup.map_subtype_le _

end CFSG

namespace CFSG.EvenSporadicStandard.HNRecog.Section3Model
open Subgroup
variable {G : Type} [Group G]

end CFSG.EvenSporadicStandard.HNRecog.Section3Model

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Open
open Subgroup
open scoped commutatorElement Pointwise
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem s16c1_zpowers_le_pCoreOf {z : G} (hz : z ^ 2 = 1) :
    Subgroup.zpowers z ≤ pCoreOf 2 (centralizer ({z} : Set G)) := by
  let H := centralizer ({z} : Set G)
  have hzH : z ∈ H := by
    rw [Subgroup.mem_centralizer_iff]
    intro y hy
    rw [Set.mem_singleton_iff] at hy
    rw [hy]
  have hnormal : (Subgroup.zpowers (⟨z, hzH⟩ : ↥H)).Normal := by
    apply Subgroup.normal_of_le_center
    rw [Subgroup.zpowers_le, Subgroup.mem_center_iff]
    intro g
    apply Subtype.ext
    exact ((Subgroup.mem_centralizer_iff.mp g.2) z (by simp)).symm
  have hpg : IsPGroup 2 (Subgroup.zpowers (⟨z, hzH⟩ : ↥H)) := by
    apply IsPGroup.of_card_dvd_pow (n := 1)
    rw [Nat.card_zpowers]
    simpa using (orderOf_dvd_iff_pow_eq_one.mpr (show (⟨z, hzH⟩ : ↥H) ^ 2 = 1 by
      apply Subtype.ext
      simpa using hz))
  rw [Subgroup.zpowers_le]
  change z ∈ (CFSG.pCore 2 ↥H).map H.subtype
  exact ⟨⟨z, hzH⟩, le_sSup (s := {K : Subgroup ↥H | K.Normal ∧ IsPGroup 2 K})
    ⟨hnormal, hpg⟩ (Subgroup.mem_zpowers _), rfl⟩

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.Quasithin.HSRuLoc.Lift
open CFSG.Open
open scoped Pointwise
variable {G : Type} [Group G]

public theorem pCore_eq_subgroupOf_pCoreOf (K : Subgroup G) :
    CFSG.pCore 2 ↥K = (pCoreOf 2 K).subgroupOf K := by
  have h1 : CFSG.Open.pCore 2 ↥K = CFSG.pCore 2 ↥K := rfl
  exact (Subgroup.comap_map_eq_self_of_injective K.subtype_injective _).symm

end CFSG.Quasithin.HSRuLoc.Lift

namespace CFSG.GH74.QTGen4.Ku
open CFSG.Open
open scoped IsMulCommutative
variable {G : Type} [Group G]

public theorem _root_.CFSG.ComponentClassification.FooteLit.F5.isElemAbelian_of_mul_self {E : Subgroup G} (hE : ∀ x ∈ E, x * x = 1) : IsElemAbelian 2 E := by
  refine ⟨⟨⟨fun a b => ?_⟩⟩, fun x hx => by rw [pow_two]; exact hE x hx⟩
  apply Subtype.ext
  have ha := hE a a.2
  have hb := hE b b.2
  have hab := hE (a * b) (mul_mem a.2 b.2)
  have h1 : ((a : G) * b)⁻¹ = (a : G) * b := inv_eq_of_mul_eq_one_right hab
  rw [mul_inv_rev, inv_eq_of_mul_eq_one_right ha, inv_eq_of_mul_eq_one_right hb] at h1
  exact h1.symm

end CFSG.GH74.QTGen4.Ku

namespace CFSG.Quasithin.F53B1
open CFSG.Open
open scoped commutatorElement
variable {G : Type*} [Group G]

public theorem _root_.CFSG.Quasithin.KGC31.Hex.pCoreOf_subgroupOf' (X : Subgroup G) :
    (pCoreOf 2 X).subgroupOf X = CFSG.Open.pCore 2 ↥X := by
  unfold pCoreOf Subgroup.subgroupOf
  exact Subgroup.comap_map_eq_self_of_injective X.subtype_injective _

end CFSG.Quasithin.F53B1

namespace CFSG.LocalAnalysis.GLTheoremA.S267.ModelGen
open CFSG.Open
open scoped commutatorElement

public theorem _root_.CFSG.LocalAnalysis.RankFourTheoremC.crossRank_isElemAbelian_of_le {G : Type*} [Group G] {p : ℕ} {E F : Subgroup G}
    (hE : IsElemAbelian p E) (hFE : F ≤ E) : IsElemAbelian p F :=
  ⟨⟨⟨fun a b => Subtype.ext (by
      have := hE.1.is_comm.comm (⟨a, hFE a.2⟩ : E) ⟨b, hFE b.2⟩
      exact congrArg (fun x : E => (x : G)) this)⟩⟩, fun x hx => hE.2 x (hFE hx)⟩

end CFSG.LocalAnalysis.GLTheoremA.S267.ModelGen

namespace CFSG.LocalAnalysis.RankThreeTheoremC.L32Insp
open CFSG.Open
open Subgroup
open scoped MatrixGroups

public theorem _root_.CFSG.EvenSporadicStandard.HNRecog.Section3.gzNo_isElemAbelian {G : Type*} [Group G] {E : Subgroup G}
    (h : ∀ x ∈ E, x ^ 2 = 1) : IsElemAbelian 2 E := by
  refine ⟨⟨⟨fun a b => Subtype.ext ?_⟩⟩, h⟩
  have hinv : ∀ y ∈ E, y⁻¹ = y := fun y hy =>
    inv_eq_of_mul_eq_one_right (by rw [← sq]; exact h y hy)
  change (a : G) * b = b * a
  rw [← hinv _ (mul_mem a.2 b.2), mul_inv_rev, hinv _ a.2, hinv _ b.2]

end CFSG.LocalAnalysis.RankThreeTheoremC.L32Insp

namespace CFSG.LocalAnalysis.RankThreeUC.S15
open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem tiPair_comm {p : ℕ} {A : Subgroup G} (hA : CFSG.Open.IsElemAbelian p A) {a b : G}
    (ha : a ∈ A) (hb : b ∈ A) : a * b = b * a :=
  congrArg Subtype.val (isMulCommutative_iff.mp hA.1 ⟨a, ha⟩ ⟨b, hb⟩)

end CFSG.LocalAnalysis.RankThreeUC.S15

namespace CFSG.GH74.Uniqueness.SU.SU1
open Subgroup
variable {G : Type*} [Group G]

public theorem _root_.CFSG.EvenSporadicStandard.Solomon78.wsup_isElemAbelian_iff {p : ℕ} {E : Subgroup G} :
    Open.IsElemAbelian p E ↔ (∀ a ∈ E, ∀ b ∈ E, a * b = b * a) ∧ ∀ a ∈ E, a ^ p = 1 := by
  constructor
  · rintro ⟨hc, hp⟩
    refine ⟨fun a ha b hb => ?_, hp⟩
    have := hc.is_comm.comm ⟨a, ha⟩ ⟨b, hb⟩
    exact congrArg Subtype.val this
  · rintro ⟨hc, hp⟩
    exact ⟨⟨⟨fun a b => Subtype.ext (hc a.1 a.2 b.1 b.2)⟩⟩, hp⟩

end CFSG.GH74.Uniqueness.SU.SU1

namespace CFSG.LocalAnalysis.GLTheoremA
open CFSG.Open
variable {M : Type} [Group M]

public theorem elemAbelian_of_comm_exp {p : ℕ} {E : Subgroup M}
    (hc : ∀ a ∈ E, ∀ b ∈ E, a * b = b * a) (hp : ∀ x ∈ E, x ^ p = 1) : IsElemAbelian p E :=
  ⟨⟨⟨fun a b => Subtype.ext (hc a a.2 b b.2)⟩⟩, hp⟩

end CFSG.LocalAnalysis.GLTheoremA

namespace CFSG.Quasithin.E2
open scoped MatrixGroups
variable {G : Type} [Group G]

end CFSG.Quasithin.E2

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Open
open Subgroup
open scoped commutatorElement Pointwise IsMulCommutative

public theorem s16e_core_isElemAbelian_map {A B : Type*} [Group A] [Group B] {p : ℕ}
    {N : Subgroup A} (hN : IsElemAbelian p N) (e : A ≃* B) :
    IsElemAbelian p (N.map e.toMonoidHom) := by
  constructor
  · refine IsMulCommutative.of_comm fun x y => ?_
    obtain ⟨a, ha, hax⟩ := x.2
    obtain ⟨b, hb, hby⟩ := y.2
    apply Subtype.ext
    show (x : B) * y = y * x
    rw [← hax, ← hby, ← map_mul, ← map_mul]
    congr 1
    exact congrArg Subtype.val (hN.1.is_comm.comm ⟨a, ha⟩ ⟨b, hb⟩)
  · rintro x ⟨a, ha, hax⟩
    rw [← hax, ← map_pow, hN.2 a ha, map_one]

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.Quasithin.S153M
open CFSG.Open
open scoped commutatorElement

public theorem pCoreTwo_pCoreOf_eq {G : Type*} [Group G] (X : Subgroup G) :
    pCoreOf 2 X = (CFSG.pCore 2 ↥X).map X.subtype := by
  unfold pCoreOf
  with_reducible rfl

end CFSG.Quasithin.S153M

namespace CFSG.LocalAnalysis.EvenBN.TrialityD4.ProductCase.ProductN1SylowAux
open Subgroup
open CFSG.Open
open scoped MatrixGroups commutatorElement
variable {G : Type*} [Group G]

public theorem _root_.CFSG.StandardType.RCKC1.rckGL1_pCoreOf_le (A : Subgroup G) : pCoreOf 2 A ≤ A := by
  rintro _ ⟨x, -, rfl⟩
  exact x.2

end CFSG.LocalAnalysis.EvenBN.TrialityD4.ProductCase.ProductN1SylowAux

namespace CFSG.HardMathSupport.Solomon.Coordinator.ChevQ.F4InnerExAux
open CFSG.Open
open scoped MatrixGroups commutatorElement

public theorem _root_.CFSG.Quasithin.SBd19F.isElemAbelian_zpowers_of_cube {Ω : Type*} [Group Ω] {x : Ω} (hx : x ^ 3 = 1) :
    IsElemAbelian 3 (Subgroup.zpowers x) := by
  refine ⟨inferInstance, fun y hy => ?_⟩
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 hy
  rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hx, one_zpow]

end CFSG.HardMathSupport.Solomon.Coordinator.ChevQ.F4InnerExAux

namespace CFSG.GH74.QTGen4.DSGen4.FaithfulA5
open CFSG.Open
open scoped commutatorElement IsMulCommutative

public theorem _root_.CFSG.RankThree.PartTwo.Sec17.PropU.pu_pCoreOf_le (p : ℕ) {G : Type} [Group G] (H : Subgroup G) : pCoreOf p H ≤ H := by
  intro x hx
  obtain ⟨y, _, rfl⟩ := Subgroup.mem_map.mp hx
  exact y.2

end CFSG.GH74.QTGen4.DSGen4.FaithfulA5

namespace CFSG.RankThree.PartTwo.Sec8.Hering418
open CFSG
open CFSG.Open

public theorem isElemAbelian_of_injective_map {C Q : Type*} [Group C] [Group Q] (π : C →* Q)
    {E : Subgroup C} (hinj : Function.Injective (π.comp E.subtype))
    (hE : IsElemAbelian 3 (E.map π)) : IsElemAbelian 3 E := by
  refine ⟨⟨⟨fun x y => ?_⟩⟩, fun x hx => ?_⟩
  · apply hinj
    have hx' : π x ∈ E.map π := ⟨x, x.2, rfl⟩
    have hy' : π y ∈ E.map π := ⟨y, y.2, rfl⟩
    have := congrArg Subtype.val (hE.1.is_comm.comm ⟨π x, hx'⟩ ⟨π y, hy'⟩)
    simpa using this
  · have h3 : (⟨x, hx⟩ : E) ^ 3 = 1 := by
      apply hinj
      have hx' : π x ∈ E.map π := ⟨x, hx, rfl⟩
      have := hE.2 _ hx'
      simpa using this
    simpa using congrArg Subtype.val h3

end CFSG.RankThree.PartTwo.Sec8.Hering418

namespace CFSG.Quasithin.SBc13
open CFSG.Open
open scoped commutatorElement
variable {G : Type*} [Group G]

public theorem map_pCore_eq_pCoreOf_J1 (J : Subgroup G) :
    (CFSG.pCore 2 ↥J).map J.subtype = pCoreOf 2 J := by
  unfold pCoreOf
  with_reducible rfl

end CFSG.Quasithin.SBc13

namespace CFSG.AGLEmbedding
open CFSG.Open

public theorem _root_.CFSG.LocalAnalysis.RankThreeTheoremC.WeakClosureHeis.isElemAbelian_range_of_comm' {V X : Type*} [Group V] [Group X] {q : ℕ} (φ : V →* X)
    (hcomm : ∀ a b : V, a * b = b * a) (hexp : ∀ a : V, a ^ q = 1) :
    IsElemAbelian q φ.range := by
  refine ⟨⟨⟨fun x y => Subtype.ext ?_⟩⟩, ?_⟩
  · obtain ⟨_, a, rfl⟩ := x
    obtain ⟨_, b, rfl⟩ := y
    simp only [Subgroup.coe_mul]
    rw [← map_mul, ← map_mul, hcomm]
  · rintro _ ⟨a, rfl⟩
    rw [← map_pow, hexp, map_one]

end CFSG.AGLEmbedding

namespace CFSG.RankThreeEvenClassification.Helpers
universe u
open CFSG.Open

public theorem _root_.CFSG.RankThreeCoreUniqueness.Helpers.elementary_isPGroup {G : Type u} [Group G] (prime : ℕ)
    (subgroup : Subgroup G) (hab : IsElemAbelian prime subgroup) : IsPGroup prime subgroup := by
  apply IsPGroup.of_exponent_dvd_pow (n := 1)
  rw [pow_one]
  apply Monoid.exponent_dvd_of_forall_pow_eq_one
  intro element
  apply Subtype.ext
  exact hab.2 element element.property

end CFSG.RankThreeEvenClassification.Helpers

namespace CFSG.GH74.QTGen4.DSGen4.DSBJV1
open CFSG.Open
open scoped commutatorElement
variable {G : Type} [Group G]

public theorem _root_.CFSG.LocalAnalysis.WeakClosure81.b12_TwelveSubgroup_isPGroup_of_isElemAbelian {E : Subgroup G} (hE : IsElemAbelian 2 E) :
    IsPGroup 2 ↥E := by
  intro g
  refine ⟨1, ?_⟩
  apply Subtype.ext
  simpa using hE.2 g.1 g.2

end CFSG.GH74.QTGen4.DSGen4.DSBJV1

namespace CFSG.LocalAnalysis.EvenBN.Tits.N.P5.Strong
open Subgroup
open CFSG.Open
open scoped Pointwise commutatorElement
variable {G : Type*} [Group G]

public theorem _root_.CFSG.LocalAnalysis.RankThreeTheoremC.parity_comm {A : Subgroup G} (hA : IsElemAbelian 2 A) {a b : G} (ha : a ∈ A)
    (hb : b ∈ A) : a * b = b * a :=
  isMulCommutative_iff_of_setLike.1 hA.1 a ha b hb

end CFSG.LocalAnalysis.EvenBN.Tits.N.P5.Strong

namespace CFSG.QuasithinUnique
open CFSG.Open
variable {G : Type} [Group G] [Finite G]

public theorem rankSet_bddAbove (H : Subgroup G) :
    BddAbove {k : ℕ | ∃ E : Subgroup G, E ≤ H ∧ IsElemAbelian 2 E ∧ Nat.card E = 2 ^ k} :=
  ⟨Nat.card G, by
    rintro k ⟨E, -, -, hk⟩
    calc k ≤ 2 ^ k := (Nat.lt_pow_self (by norm_num)).le
      _ = Nat.card E := hk.symm
      _ ≤ Nat.card G := Subgroup.card_le_card_group E⟩

end CFSG.QuasithinUnique

namespace CFSG.Quasithin.S153G93D
open CFSG.Open
open scoped commutatorElement
variable {G : Type} [Group G] {Γ : Subgroup G}

public theorem pCore_eq_bot_of_pCoreOf (hO2 : pCoreOf 2 Γ = ⊥) : CFSG.pCore 2 ↥Γ = ⊥ := by
  have h := hO2
  unfold pCoreOf at h
  exact (Subgroup.map_eq_bot_iff_of_injective _ Γ.subtype_injective).mp h

end CFSG.Quasithin.S153G93D

namespace CFSG.Quasithin.H13.S126C
open CFSG.Open

public theorem _root_.CFSG.LocalAnalysis.GLTheoremB.MovingAround.Inputs256c.isElemAbelian_closure_pair_three {G : Type*} [Group G] {a b : G} (ha : a ^ 3 = 1)
    (hb : b ^ 3 = 1) (hab : Commute a b) :
    IsElemAbelian 3 (Subgroup.closure ({a, b} : Set G)) := by
  have hpw : ({a, b} : Set G).Pairwise Commute := by
    intro x hx y hy _
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact Commute.refl _
    · exact hab
    · exact hab.symm
    · exact Commute.refl _
  have hc := Subgroup.isMulCommutative_closure hpw
  refine ⟨hc, fun x hx => ?_⟩
  induction hx using Subgroup.closure_induction with
  | mem y hy =>
    rcases hy with rfl | rfl
    · exact ha
    · exact hb
  | one => exact one_pow 3
  | mul x y hx hy ihx ihy =>
    have hxy : Commute x y := congrArg Subtype.val (hc.is_comm.comm ⟨x, hx⟩ ⟨y, hy⟩)
    rw [hxy.mul_pow, ihx, ihy, one_mul]
  | inv x hx ihx => rw [inv_pow, ihx, inv_one]

end CFSG.Quasithin.H13.S126C

namespace CFSG.LocalAnalysis.WeakClosure81
open CFSG.Open
open Subgroup
open scoped Pointwise
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.RankThree.GF2n.Stroth80.isElemAbelian_two_closure {S : Set G} (hcomm : ∀ a ∈ S, ∀ b ∈ S, a * b = b * a)
    (hsq : ∀ a ∈ S, a ^ 2 = 1) : IsElemAbelian 2 (Subgroup.closure S) := by
  have h1 : ∀ x ∈ Subgroup.closure S, ∀ b ∈ S, x * b = b * x := by
    intro x hx b hb
    have hle : Subgroup.closure S ≤ Subgroup.centralizer ({b} : Set G) := by
      rw [Subgroup.closure_le]
      intro a ha
      rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff]
      intro y hy
      rw [Set.mem_singleton_iff] at hy
      subst hy
      exact hcomm y hb a ha
    exact (Subgroup.mem_centralizer_iff.1 (hle hx) b (Set.mem_singleton b)).symm
  have h2 : ∀ x ∈ Subgroup.closure S, ∀ y ∈ Subgroup.closure S, x * y = y * x := by
    intro x hx y hy
    have hle : Subgroup.closure S ≤ Subgroup.centralizer ({x} : Set G) := by
      rw [Subgroup.closure_le]
      intro a ha
      rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff]
      intro z hz
      rw [Set.mem_singleton_iff] at hz
      subst hz
      exact h1 z hx a ha
    exact Subgroup.mem_centralizer_iff.1 (hle hy) x (Set.mem_singleton x)
  refine ⟨⟨⟨fun a b => Subtype.ext (h2 a a.2 b b.2)⟩⟩, ?_⟩
  intro x hx
  induction hx using Subgroup.closure_induction with
  | mem a ha => exact hsq a ha
  | one => exact one_pow 2
  | mul a b ha hb iha ihb =>
    rw [(show Commute a b from h2 a ha b hb).mul_pow, iha, ihb, mul_one]
  | inv a ha iha => rw [inv_pow, iha, inv_one]

end CFSG.LocalAnalysis.WeakClosure81

namespace CFSG.LocalAnalysis.GLTheoremB.MovingAround.Lemma1114
open CFSG.Open
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem not_isCyclic_of_elemAb {A : Subgroup G} (hAel : IsElemAbelian 3 A) (hA27 : Nat.card A = 27) :
    ¬ IsCyclic ↥A := by
  intro hc
  have : IsCyclic ↥A := hc
  have h1 := IsCyclic.exponent_eq_card (α := ↥A)
  have hdvd : Monoid.exponent ↥A ∣ 3 :=
    Monoid.exponent_dvd_of_forall_pow_eq_one (fun x : ↥A => Subtype.ext (by simpa using hAel.2 (x : G) x.2))
  rw [h1, hA27] at hdvd
  norm_num at hdvd

end CFSG.LocalAnalysis.GLTheoremB.MovingAround.Lemma1114

namespace CFSG.LocalAnalysis.GLTheoremA.KD264Lie.X1Exc
open CFSG.Open
variable {G : Type*} [Group G]

public theorem _root_.CFSG.RankThree.PartTwo.Late.item1923Two_isElemAbelian_mono {p : ℕ} {K E : Subgroup G} (hKE : K ≤ E) (hE : IsElemAbelian p E) :
    IsElemAbelian p K := by
  refine ⟨⟨⟨fun a b => ?_⟩⟩, fun x hx => hE.2 x (hKE hx)⟩
  apply Subtype.ext
  have h := congrArg Subtype.val (hE.1.is_comm.comm ⟨a, hKE a.2⟩ ⟨b, hKE b.2⟩)
  simpa using h

end CFSG.LocalAnalysis.GLTheoremA.KD264Lie.X1Exc

namespace CFSG.RankThree.PartTwo.Sec13.KF135Proof.FamOdd

public theorem _root_.CFSG.StandardType.ggL45NtVacSz_card_le_of_isElemAbelian_of_isCyclic {G : Type*} [Group G] [Finite G] {q : ℕ}
    (hq : q.Prime) {E : Subgroup G} (hE : CFSG.Open.IsElemAbelian q E) (hc : IsCyclic E) :
    Nat.card E ≤ q := by
  obtain ⟨g, hg⟩ := hc.exists_generator
  have h1 : Nat.card E = orderOf g := (orderOf_eq_card_of_forall_mem_zpowers hg).symm
  have h2 : orderOf g ∣ q := orderOf_dvd_of_pow_eq_one (Subtype.ext (by simpa using hE.2 _ g.2))
  rw [h1]
  exact Nat.le_of_dvd hq.pos h2

end CFSG.RankThree.PartTwo.Sec13.KF135Proof.FamOdd

namespace CFSG.LinearAlgebra.RootGroupSL
open CFSG.Open

public theorem _root_.CFSG.LinearAlgebra.RootGroupSL.le_pCoreOf_of_normal_aux {G : Type*} [Group G] {p : ℕ} {N H : Subgroup G}
    (hNH : N ≤ H) (hN : (N.subgroupOf H).Normal) (hp : IsPGroup p N) :
    N ≤ pCoreOf p H := by
  have hsub : IsPGroup p (N.subgroupOf H) :=
    hp.of_equiv (Subgroup.subgroupOfEquivOfLe hNH).symm
  have hcore : N.subgroupOf H ≤ CFSG.pCore p ↥H := by
    rw [CFSG.pCore_eq_iSup]
    exact le_iSup_of_le (N.subgroupOf H) (le_iSup_of_le hN (le_iSup_of_le hsub le_rfl))
  intro x hx
  refine Subgroup.mem_map.mpr ⟨⟨x, hNH hx⟩, ?_, rfl⟩
  exact hcore (Subgroup.mem_subgroupOf.mpr hx)

end CFSG.LinearAlgebra.RootGroupSL

namespace CFSG.LocalAnalysis.RankFourTheoremC
open CFSG.Open
open Subgroup
variable {G : Type*} [Group G] [Finite G] {p : ℕ}

omit [Finite G] in
public theorem crossRank_isElemAbelian_subgroupOf {E : Subgroup G} (hE : IsElemAbelian p E) (L : Subgroup G) :
    IsElemAbelian p (E.subgroupOf L) := by
  have := hE.1
  refine ⟨⟨⟨fun a b => ?_⟩⟩, fun y hy => ?_⟩
  · apply Subtype.ext
    apply Subtype.ext
    have ha : ((a : L) : G) ∈ E := a.2
    have hb : ((b : L) : G) ∈ E := b.2
    exact setLike_mul_comm ha hb
  · apply Subtype.ext
    have := hE.2 (y : G) hy
    simpa using this

end CFSG.LocalAnalysis.RankFourTheoremC

namespace CFSG.ClassicalInvolution.Q3.PhilipHall.Frame.FrameAEmptyPf
open CFSG.Open
open scoped Matrix
set_option linter.unusedSectionVars false
variable {X : Type} [Group X]

public theorem _root_.CFSG.ClassicalInvolution.Generic.DeltaClosure.comm_of_mem_elemAbelian {E : Subgroup X} (hE : IsElemAbelian 2 E) {a b : X} (ha : a ∈ E)
    (hb : b ∈ E) : a * b = b * a := by
  have := hE.1.1.comm ⟨a, ha⟩ ⟨b, hb⟩
  simpa using congrArg Subtype.val this

end CFSG.ClassicalInvolution.Q3.PhilipHall.Frame.FrameAEmptyPf

namespace CFSG.RankThree.GF2n.Stroth80
open CFSG
open CFSG.Open
open scoped commutatorElement Matrix
variable {G : Type} [Group G] [Finite G]

end CFSG.RankThree.GF2n.Stroth80

namespace CFSG.LocalAnalysis.UniquenessCase.UCK.K38B
open Subgroup
open CFSG.Open
variable {G : Type} [Group G] [Finite G]

end CFSG.LocalAnalysis.UniquenessCase.UCK.K38B

namespace CFSG.Quasithin.A94.Gen
open CFSG.Open
variable {G : Type} [Group G]

public theorem _root_.CFSG.CGT.PushingUpLit.ThmOne.ThreeTen.isElemAbelian_two_map_of_hom {G' : Type} [Group G'] (f : G →* G') {X : Subgroup G}
    (hX : IsElemAbelian 2 X) : IsElemAbelian 2 (X.map f) := by
  refine ⟨⟨⟨fun a b => ?_⟩⟩, fun x hx => ?_⟩
  · obtain ⟨a', ha', ha⟩ := a.2
    obtain ⟨b', hb', hb⟩ := b.2
    apply Subtype.ext
    show (a : G') * b = b * a
    rw [← ha, ← hb, ← map_mul, ← map_mul]
    exact congrArg f (congrArg Subtype.val (hX.1.is_comm.comm (⟨a', ha'⟩ : X) ⟨b', hb'⟩))
  · obtain ⟨x', hx', rfl⟩ := hx
    rw [← map_pow, hX.2 x' hx', map_one]

end CFSG.Quasithin.A94.Gen

namespace CFSG.StandardType.FrameRoute
open CFSG.Open
open scoped commutatorElement

public lemma _root_.CFSG.LocalAnalysis.RankThreeTheoremC.r1s_isElemAbelian_map {J Q : Type*} [Group J] [Group Q] (φ : J →* Q)
    {E : Subgroup J} (hE : IsElemAbelian 3 E) : IsElemAbelian 3 (E.map φ) := by
  refine ⟨?_, ?_⟩
  · have : IsMulCommutative E := hE.1
    exact Subgroup.map_isMulCommutative (H := E) φ
  · intro x hx
    obtain ⟨e, he, rfl⟩ := Subgroup.mem_map.mp hx
    rw [← map_pow, hE.2 e he, map_one]

end CFSG.StandardType.FrameRoute

namespace CFSG.LocalAnalysis.GLTheoremA.S8.L84
open CFSG.Open
open scoped commutatorElement

public theorem _root_.CFSG.LocalAnalysis.GLTheoremA.S11.y10xE_le_pRank {G : Type} [Group G] [Finite G] {p : ℕ} (hp : p.Prime) {H E : Subgroup G}
    (hEH : E ≤ H) (hE : IsElemAbelian p E) {k : ℕ} (hk : Nat.card E = p ^ k) : k ≤ CFSG.Open.pRank p H := by
  unfold CFSG.Open.pRank
  apply le_csSup
  · refine ⟨Nat.card G, ?_⟩
    intro m hm
    obtain ⟨E', -, -, hm'⟩ := hm
    have h1 : p ^ m ≤ Nat.card G := by
      rw [← hm']
      exact Subgroup.card_le_card_group E'
    exact le_trans (Nat.le_of_lt (Nat.lt_pow_self hp.one_lt)) h1
  · exact ⟨E, hEH, hE, hk⟩

end CFSG.LocalAnalysis.GLTheoremA.S8.L84

namespace CFSG.ASVolI.ChIJK.RuType.BridgeOne
open CFSG.Open
open scoped MatrixGroups
variable {G : Type} [Group G]

end CFSG.ASVolI.ChIJK.RuType.BridgeOne

namespace CFSG.LocalAnalysis.RankThreeTheoremC.SL3Lift
open CFSG
set_option linter.unusedSectionVars false
variable {X : Type} [Group X] [Finite X]

public theorem bddAbove_elemAbelian_exponents (R : Subgroup X) :
    BddAbove {k | ∃ E : Subgroup X, E ≤ R ∧ Open.IsElemAbelian 3 E ∧ Nat.card E = 3 ^ k} := by
  refine ⟨Nat.card X, ?_⟩
  rintro k ⟨E, -, -, hE⟩
  have h1 : Nat.card E ≤ Nat.card X := Subgroup.card_le_card_group E
  have h2 : k < 3 ^ k := Nat.lt_pow_self (by norm_num)
  omega

end CFSG.LocalAnalysis.RankThreeTheoremC.SL3Lift

namespace CFSG.Quasithin.H13.Ch4.J4KX
variable {Q : Type} [Group Q] [Finite Q]

public theorem _root_.CFSG.LocalAnalysis.GLTheoremA.u6_le_pRank {H E : Subgroup Q} {k : ℕ} (hEH : E ≤ H)
    (hE : CFSG.Open.IsElemAbelian 3 E) (hk : Nat.card E = 3 ^ k) :
    k ≤ CFSG.Open.pRank 3 H := by
  unfold CFSG.Open.pRank
  apply le_csSup
  · refine ⟨Nat.card Q, fun m hm => ?_⟩
    obtain ⟨F, -, -, hFc⟩ := hm
    have h1 : Nat.card F ≤ Nat.card Q := Subgroup.card_le_card_group F
    rw [hFc] at h1
    exact le_of_lt ((Nat.lt_pow_self (by norm_num : 1 < 3)).trans_le h1)
  · exact ⟨E, hEH, hE, hk⟩

end CFSG.Quasithin.H13.Ch4.J4KX

namespace CFSG.Quasithin.H13.Ch4.CentK
open CFSG.Open
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem mem_pCoreOf_of_mem_pCore_lemma27 {H : Subgroup G} {w : ↥H}
    (hw : w ∈ CFSG.pCore 2 ↥H) : (w : G) ∈ pCoreOf 2 H :=
  Subgroup.mem_map_of_mem H.subtype hw

end CFSG.Quasithin.H13.Ch4.CentK

namespace CFSG.LocalAnalysis.RankFourTheoremC.PEmpty
open CFSG
open CFSG.Open
open Subgroup
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

end CFSG.LocalAnalysis.RankFourTheoremC.PEmpty

namespace CFSG.ComponentClassification.RankTwoOddLie
open Subgroup
open scoped MatrixGroups commutatorElement
variable {H : Type*} [Group H] {X : Subgroup H}

public theorem _root_.CFSG.le_normalizer_inf_self {J X : Subgroup H} (hJX : J ≤ normalizer (X : Set H)) :
    J ≤ normalizer ((J ⊓ X : Subgroup H) : Set H) := by
  intro j hj
  rw [mem_normalizer_iff]
  intro y
  constructor
  · intro hy
    obtain ⟨hyJ, hyX⟩ := Subgroup.mem_inf.mp hy
    exact Subgroup.mem_inf.mpr ⟨J.mul_mem (J.mul_mem hj hyJ) (J.inv_mem hj),
      (mem_normalizer_iff.mp (hJX hj) y).mp hyX⟩
  · intro hy
    obtain ⟨hyJ, hyX⟩ := Subgroup.mem_inf.mp hy
    refine Subgroup.mem_inf.mpr ⟨?_, (mem_normalizer_iff.mp (hJX hj) y).mpr hyX⟩
    have := J.mul_mem (J.mul_mem (J.inv_mem hj) hyJ) hj
    simpa [mul_assoc] using this

end CFSG.ComponentClassification.RankTwoOddLie

namespace CFSG.HardMathSupport.Dickson.Sec6.Gen3D4
open CFSG.Open
set_option linter.unusedSectionVars false

public theorem _root_.CFSG.LocalAnalysis.UniquenessCase.UC22.uc22p20d_isElemAbelian_map {G H : Type*} [Group G] [Group H] (f : G →* H)
    (_hf : Function.Injective f) {p : ℕ} {B : Subgroup G} (hB : IsElemAbelian p B) :
    IsElemAbelian p (B.map f) := by
  refine ⟨⟨⟨fun a b => ?_⟩⟩, fun y hy => ?_⟩
  · obtain ⟨x, hx, hxa⟩ := Subgroup.mem_map.1 a.2
    obtain ⟨z, hz, hzb⟩ := Subgroup.mem_map.1 b.2
    apply Subtype.ext
    have h := congrArg Subtype.val (hB.1.is_comm.comm ⟨x, hx⟩ ⟨z, hz⟩)
    simp only [Subgroup.coe_mul] at h ⊢
    rw [← hxa, ← hzb, ← map_mul, ← map_mul, h]
  · obtain ⟨x, hx, rfl⟩ := Subgroup.mem_map.1 hy
    rw [← map_pow, hB.2 x hx, map_one]

end CFSG.HardMathSupport.Dickson.Sec6.Gen3D4

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Open
open Subgroup

public theorem s1614e3_isElemAbelian_range {A G : Type*} [Group A] [Group G] {p : ℕ}
    (hcomm : ∀ a b : A, a * b = b * a) (hpow : ∀ a : A, a ^ p = 1) (f : A →* G) :
    IsElemAbelian p f.range := by
  refine ⟨⟨⟨fun a b => ?_⟩⟩, fun y hy => ?_⟩
  · obtain ⟨x, hx⟩ := MonoidHom.mem_range.1 a.2
    obtain ⟨z, hz⟩ := MonoidHom.mem_range.1 b.2
    apply Subtype.ext
    change (a : G) * b = b * a
    rw [← hx, ← hz, ← map_mul, ← map_mul, hcomm]
  · obtain ⟨x, hx⟩ := MonoidHom.mem_range.1 hy
    rw [← hx, ← map_pow, hpow, map_one]

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.Quasithin.B5
open CFSG.Open
open scoped commutatorElement

public theorem elemAbelian_le_of_two_quotient {G : Type} [Group G] (L : Subgroup G) [L.Normal]
    (h2 : IsPGroup 2 (G ⧸ L)) {p : ℕ} (hp2 : p ≠ 2) (hp : p.Prime) {E : Subgroup G}
    (hE : IsElemAbelian p E) : E ≤ L := by
  intro x hx
  obtain ⟨n, hn⟩ := h2 (QuotientGroup.mk x)
  have h1 : (QuotientGroup.mk x : G ⧸ L) ^ p = 1 := by
    rw [← QuotientGroup.mk_pow, hE.2 x hx, QuotientGroup.mk_one]
  have hcop : Nat.Coprime (2 ^ n) p :=
    Nat.Coprime.pow_left n ((Nat.coprime_primes Nat.prime_two hp).2 (Ne.symm hp2))
  have h3 : orderOf (QuotientGroup.mk x : G ⧸ L) ∣ 2 ^ n := orderOf_dvd_of_pow_eq_one hn
  have h4 : orderOf (QuotientGroup.mk x : G ⧸ L) ∣ p := orderOf_dvd_of_pow_eq_one h1
  have h5 : orderOf (QuotientGroup.mk x : G ⧸ L) = 1 := Nat.eq_one_of_dvd_coprimes hcop h3 h4
  have h6 : (QuotientGroup.mk x : G ⧸ L) = 1 := orderOf_eq_one_iff.1 h5
  exact (QuotientGroup.eq_one_iff x).1 h6

end CFSG.Quasithin.B5

namespace CFSG.StandardType.Irred937
open CFSG
open CFSG.Open

public theorem isCyclic_false_of_elemAbelian_nine {H : Type} [Group H] {P : Subgroup H}
    (hP : IsElemAbelian 3 P) (h9 : Nat.card P = 9) : ¬ IsCyclic P := by
  intro hc
  have : Finite P := Nat.finite_of_card_ne_zero (by rw [h9]; norm_num)
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := P)
  have h3 : g ^ 3 = 1 := Subtype.ext (by simpa using hP.2 g g.2)
  have := orderOf_dvd_of_pow_eq_one h3
  rw [hg, h9] at this
  norm_num at this

end CFSG.StandardType.Irred937

namespace CFSG.LieType.SemisimpleCentralizers.HeldLang
open scoped commutatorElement
variable {G : Type*} [Group G]

end CFSG.LieType.SemisimpleCentralizers.HeldLang

namespace CFSG.HardMathSupport.Timmesfeld.ComponentBalance
open CFSG.Open
variable {G : Type*} [Group G] {p : ℕ}

end CFSG.HardMathSupport.Timmesfeld.ComponentBalance

namespace CFSG.Quasithin.A312Ru
variable {Γ : Type} [Group Γ]

public theorem card_pCore_of_pCoreOf {Y : Subgroup Γ} {k : ℕ}
    (h : Nat.card (CFSG.Open.pCoreOf 2 Y) = k) : Nat.card (CFSG.pCore 2 ↥Y) = k := by
  have h1 : CFSG.Open.pCoreOf 2 Y = (CFSG.pCore 2 ↥Y).map Y.subtype := rfl
  rwa [h1, Subgroup.card_map_of_injective Y.subtype_injective] at h

end CFSG.Quasithin.A312Ru

namespace CFSG
open scoped commutatorElement
variable {G : Type*} {H : Type*} [Group G] [Group H]

public theorem comap_center_eq_center [Group.IsPerfect G] (f : G →* H) (hf : Function.Surjective f)
    (hker : f.ker ≤ Subgroup.center G) : (Subgroup.center H).comap f = Subgroup.center G := by
  ext k
  constructor
  · intro hk
    have hk' : f k ∈ Subgroup.center H := hk
    have : QuotientGroup.mk' (Subgroup.center G) k ∈ Subgroup.center (G ⧸ Subgroup.center G) := by
      rw [Subgroup.mem_center_iff]
      intro q
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective _ q
      rw [← map_mul, ← map_mul]
      apply (QuotientGroup.eq (s := Subgroup.center G)).2
      apply hker
      rw [MonoidHom.mem_ker, map_mul, map_inv, map_mul, map_mul,
        Subgroup.mem_center_iff.1 hk' (f g), inv_mul_cancel]
    rw [Group.IsPerfect.center_quotient_center_eq_bot, Subgroup.mem_bot] at this
    exact (QuotientGroup.eq_one_iff k).1 this
  · intro hk
    rw [Subgroup.mem_comap, Subgroup.mem_center_iff]
    intro h
    obtain ⟨g, rfl⟩ := hf h
    rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.1 hk g]

end CFSG

namespace CFSG.RankThree.PartTwo.Sec21.FF79
open CFSG
variable {G : Type} [Group G] [Finite G]

public theorem ff79_pRank_le_card (H : Subgroup G) : CFSG.Open.pRank 3 H ≤ Nat.card G := by
  refine csSup_le' ?_
  rintro k ⟨E, -, -, hE⟩
  have h1 : 3 ^ k ≤ Nat.card G := hE ▸ Subgroup.card_le_card_group E
  exact (Nat.lt_pow_self (by norm_num)).le.trans h1

end CFSG.RankThree.PartTwo.Sec21.FF79

namespace CFSG.HardMathSupport.Solomon.Coordinator.ChevQ

public theorem card_le_center_torsion {L : Type} [Group L] [Finite L] {p : ℕ} {E : Subgroup L}
    (hE : CFSG.Open.IsElemAbelian p E) (hZ : E ≤ Subgroup.center L) :
    Nat.card E ≤ Nat.card {z : Subgroup.center L // z ^ p = 1} := by
  refine Nat.card_le_card_of_injective (fun x => ⟨⟨x.1, hZ x.2⟩, Subtype.ext (hE.2 x.1 x.2)⟩) ?_
  intro x y hxy
  exact Subtype.ext (congrArg (fun w : {z : Subgroup.center L // z ^ p = 1} => (w.1 : L)) hxy)

end CFSG.HardMathSupport.Solomon.Coordinator.ChevQ

namespace CFSG.Quasithin.H13.NF314pt
open CFSG.Open
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem mem_pCore_subtype {H' : Subgroup G} {g : G} (hg : g ∈ pCoreOf 2 H') (hgH : g ∈ H') :
    (⟨g, hgH⟩ : ↥H') ∈ CFSG.pCore 2 ↥H' := by
  have hg' : g ∈ (CFSG.pCore 2 ↥H').map H'.subtype := hg
  obtain ⟨y, hy, hyg⟩ := hg'
  have hyeq : y = ⟨g, hgH⟩ := Subtype.ext hyg
  rw [← hyeq]
  exact hy

end CFSG.Quasithin.H13.NF314pt

namespace CFSG.Quasithin.H13.B45L34

public theorem _root_.CFSG.ASVolI.burnsideF429_isElemAbelian_comap {M N : Type*} [Group M] [Group N] {f : M →* N}
    (hf : Function.Injective f) {E : Subgroup N} (hE : CFSG.Open.IsElemAbelian 2 E) :
    CFSG.Open.IsElemAbelian 2 (E.comap f) := by
  obtain ⟨hc, hx⟩ := hE
  refine ⟨⟨⟨fun a b => ?_⟩⟩, fun x hx' => hf (by rw [map_pow, map_one]; exact hx _ hx')⟩
  apply Subtype.ext
  apply hf
  have h1 := hc.is_comm.comm ⟨f a, a.2⟩ ⟨f b, b.2⟩
  have h2 := congrArg Subtype.val h1
  simpa [map_mul] using h2

end CFSG.Quasithin.H13.B45L34

namespace CFSG.LocalAnalysis.GLTheoremA.KD264Lie

public theorem _root_.CFSG.LocalAnalysis.GLTheoremA.KD264Lie.isElemAbelian_three_map {G G' : Type} [Group G] [Group G'] (φ : G ≃* G')
    {E : Subgroup G} (hE : CFSG.Open.IsElemAbelian 3 E) :
    CFSG.Open.IsElemAbelian 3 (E.map φ.toMonoidHom) := by
  have hcomm : IsMulCommutative ↥(E.map φ.toMonoidHom) := by
    refine ⟨⟨fun a b => ?_⟩⟩
    obtain ⟨a', ha', ha⟩ := Subgroup.mem_map.mp a.2
    obtain ⟨b', hb', hb⟩ := Subgroup.mem_map.mp b.2
    apply Subtype.ext
    have hab := congrArg Subtype.val (hE.1.is_comm.comm ⟨a', ha'⟩ ⟨b', hb'⟩)
    simp only [Subgroup.coe_mul] at hab
    show (a : G') * b = (b : G') * a
    rw [← ha, ← hb, ← map_mul, ← map_mul, hab]
  refine ⟨hcomm, ?_⟩
  intro x hx
  obtain ⟨y, hy, rfl⟩ := Subgroup.mem_map.mp hx
  rw [← map_pow, hE.2 y hy, map_one]

end CFSG.LocalAnalysis.GLTheoremA.KD264Lie

namespace CFSG.GH74.QTGen4.DSGen4.DSUA5
open CFSG.Open
open scoped commutatorElement
variable {G : Type} [Group G]

public theorem _root_.CFSG.Quasithin.szN4_mem_pCore_iff {H : Subgroup G} (z : ↥H) :
    z ∈ CFSG.Open.pCore 2 ↥H ↔ (z : G) ∈ pCoreOf 2 H := by
  constructor
  · intro hz
    exact Subgroup.mem_map_of_mem H.subtype hz
  · intro hz
    obtain ⟨w, hw, hwz⟩ := Subgroup.mem_map.mp hz
    have : w = z := Subtype.ext (by simpa using hwz)
    rw [← this]
    exact hw

end CFSG.GH74.QTGen4.DSGen4.DSUA5

namespace CFSG.LocalAnalysis.GLTheoremB.MovingAround.Lemma137
open CFSG.Open
open scoped MatrixGroups
variable {G : Type} [Group G] [Finite G]

end CFSG.LocalAnalysis.GLTheoremB.MovingAround.Lemma137

namespace CFSG.LocalAnalysis.EvenBN.TrialityD4
open Subgroup
open CFSG.Open
variable {G : Type*} [Group G]

public theorem le_centralizer_of_isElemAbelian_D4 {p : ℕ} {E : Subgroup G} (hE : IsElemAbelian p E)
    {y : G} (hy : y ∈ E) : E ≤ centralizer ({y} : Set G) := fun x hx =>
  mem_centralizer_singleton_iff.2 (congrArg Subtype.val (hE.1.is_comm.comm ⟨x, hx⟩ ⟨y, hy⟩))

end CFSG.LocalAnalysis.EvenBN.TrialityD4

namespace CFSG.LocalAnalysis.RankThreeTheoremC.SmallRankE3.Parrott.P614.P614KTr
open CFSG.Open
open Subgroup

public theorem _root_.CFSG.HardMathSupport.Solomon.Coordinator.i196_isElemAbelian_map {G H : Type*} [Group G] [Group H] (f : G →* H) {p : ℕ}
    {E : Subgroup G} (hE : IsElemAbelian p E) : IsElemAbelian p (E.map f) := by
  obtain ⟨hc, hp⟩ := hE
  refine ⟨⟨⟨fun x y => ?_⟩⟩, ?_⟩
  · obtain ⟨_, a, ha, rfl⟩ := x
    obtain ⟨_, b, hb, rfl⟩ := y
    apply Subtype.ext
    change f a * f b = f b * f a
    rw [← map_mul, ← map_mul]
    exact congrArg f (congrArg Subtype.val (hc.is_comm.comm ⟨a, ha⟩ ⟨b, hb⟩))
  · rintro _ ⟨a, ha, rfl⟩
    rw [← map_pow, hp a ha, map_one]

end CFSG.LocalAnalysis.RankThreeTheoremC.SmallRankE3.Parrott.P614.P614KTr

namespace CFSG.ASVolI

public theorem burnsideI62_twoRank_dihedral {m : ℕ} [NeZero m] (hm : Odd m) :
    CFSG.Open.twoRank (DihedralGroup m) = 1 := by
  apply IsGreatest.csSup_eq
  refine ⟨⟨Subgroup.zpowers (DihedralGroup.sr 0), le_top, ⟨⟨⟨fun a b => ?_⟩⟩, fun x hx => ?_⟩, ?_⟩,
    ?_⟩
  · obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.mp a.2
    obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp b.2
    apply Subtype.ext
    simp only [Subgroup.coe_mul]
    rw [← hi, ← hj, ← zpow_add, ← zpow_add, add_comm]
  · obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    have h2 : (DihedralGroup.sr (0 : ZMod m)) ^ 2 = 1 := by
      rw [sq]; exact DihedralGroup.sr_mul_self 0
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, h2, one_zpow]
  · rw [Nat.card_zpowers, DihedralGroup.orderOf_sr, pow_one]
  · rintro k ⟨E, -, -, hEcard⟩
    have hdvd : 2 ^ k ∣ 2 * m := by
      rw [← hEcard, ← DihedralGroup.nat_card]
      exact Subgroup.card_subgroup_dvd_card E
    by_contra hk
    push Not at hk
    have h4 : 2 ^ 2 ∣ 2 ^ k := pow_dvd_pow 2 hk
    have : 4 ∣ 2 * m := (by simpa using h4 : 4 ∣ 2 ^ k).trans hdvd
    have h2 : 2 ∣ m := by omega
    exact (Nat.not_even_iff_odd.mpr hm) (even_iff_two_dvd.mpr h2)

end CFSG.ASVolI

namespace CFSG.LocalAnalysis.GLTheoremA.S3.KM
open CFSG.Open
open Subgroup
open scoped commutatorElement Pointwise
variable {G : Type} [Group G]

public theorem _root_.CFSG.Quasithin.isElemAbelian_zpowers151b {x : G} (hx : x ^ 2 = 1) : IsElemAbelian 2 (zpowers x) := by
  refine ⟨⟨⟨fun a b => ?_⟩⟩, fun y hy => ?_⟩
  · apply Subtype.ext
    obtain ⟨i, hi⟩ := mem_zpowers_iff.1 a.2
    obtain ⟨j, hj⟩ := mem_zpowers_iff.1 b.2
    show (a : G) * b = b * a
    rw [← hi, ← hj, ← zpow_add, ← zpow_add, add_comm]
  · obtain ⟨i, rfl⟩ := mem_zpowers_iff.1 hy
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hx, one_zpow]

end CFSG.LocalAnalysis.GLTheoremA.S3.KM

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo

public theorem s15_Three_not_isCyclic_card9 {A : Type*} [Group A] {E : Subgroup A}
    (hE : CFSG.Open.IsElemAbelian 3 E) (hcard : Nat.card E = 9) : ¬ IsCyclic E := by
  intro hcyc
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := E)
  have h1 : orderOf g ∣ 3 :=
    orderOf_dvd_of_pow_eq_one (Subtype.ext (by simpa using hE.2 g g.2))
  have h2 : orderOf g ≤ 3 := Nat.le_of_dvd (by norm_num) h1
  rw [hg, hcard] at h2
  omega

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.HardMathSupport.Solomon.Coordinator

public theorem _root_.CFSG.RankThree.PartTwo.Sec15.Sylow155R1.res1Cent_exists_e9_of_mulEquiv {X X' : Type*} [Group X] [Group X'] (e : X ≃* X')
    (h : ∃ E : Subgroup X', CFSG.Open.IsElemAbelian 3 E ∧ Nat.card E = 9) :
    ∃ E : Subgroup X, CFSG.Open.IsElemAbelian 3 E ∧ Nat.card E = 9 := by
  obtain ⟨E, ⟨⟨hc⟩, hx⟩, hcard⟩ := h
  refine ⟨E.map e.symm.toMonoidHom, ⟨⟨⟨?_⟩⟩, ?_⟩, ?_⟩
  · rintro ⟨_, a, ha, rfl⟩ ⟨_, b, hb, rfl⟩
    apply Subtype.ext
    change e.symm a * e.symm b = e.symm b * e.symm a
    rw [← map_mul, ← map_mul]
    exact congrArg e.symm (congrArg Subtype.val (hc.comm ⟨a, ha⟩ ⟨b, hb⟩))
  · rintro _ ⟨a, ha, rfl⟩
    change e.symm a ^ 3 = 1
    rw [← map_pow, hx a ha, map_one]
  · rw [Subgroup.card_map_of_injective e.symm.injective]
    exact hcard

end CFSG.HardMathSupport.Solomon.Coordinator

namespace CFSG.OddStandard.HigherRank.YamadaG23
open Subgroup
open CFSG.Open
variable {Γ₁ : Type} {Γ₂ : Type} [Group Γ₁] [Group Γ₂] [Finite Γ₁] [Finite Γ₂] {f : Γ₁ →* Γ₂}

omit [Finite Γ₁] [Finite Γ₂] in
public theorem _root_.CFSG.ASVolI.burnsideC56_tr_isElemAbelian (hf : Function.Injective f) (p : ℕ) (E : Subgroup Γ₁) :
    IsElemAbelian p (E.map f) ↔ IsElemAbelian p E := by
  constructor
  · intro h
    have : IsMulCommutative (E.map f) := h.1
    refine ⟨IsMulCommutative.of_setLike_mul_comm ?_, ?_⟩
    · intro a ha b hb
      apply hf
      rw [map_mul, map_mul]
      exact setLike_mul_comm (s := E.map f) ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    · intro x hx
      apply hf
      simpa using h.2 (f x) (show f x ∈ E.map f from ⟨x, hx, rfl⟩)
  · intro h
    have : IsMulCommutative E := h.1
    refine ⟨inferInstance, ?_⟩
    rintro y ⟨x, hx, rfl⟩
    simpa using congrArg f (h.2 x hx)

end CFSG.OddStandard.HigherRank.YamadaG23

namespace CFSG.LocalAnalysis.GLTheoremA.S265C
open CFSG.Open
open scoped commutatorElement

public theorem range_isElemAbelian_of_subgroup {M Ω : Type*} [Group M] [Group Ω] {p : ℕ} {E : Subgroup Ω}
    (hE : IsElemAbelian p E) (φ : ↥E →* M) : IsElemAbelian p φ.range := by
  refine ⟨⟨⟨fun a b => ?_⟩⟩, fun x hx => ?_⟩
  · obtain ⟨a', ha'⟩ := a.2
    obtain ⟨b', hb'⟩ := b.2
    apply Subtype.ext
    show (a : M) * b = b * a
    rw [← ha', ← hb', ← map_mul, ← map_mul]
    exact congrArg φ (hE.1.is_comm.comm a' b')
  · obtain ⟨y, rfl⟩ := hx
    rw [← map_pow]
    have : y ^ p = 1 := Subtype.ext (hE.2 y y.2)
    rw [this, map_one]

end CFSG.LocalAnalysis.GLTheoremA.S265C

namespace CFSG.LocalAnalysis.RankThreeTheoremC
open CFSG.Open
open Subgroup
variable {X : Type} [Group X] [Finite X]

omit [Finite X] in
public theorem thc_isElemAbelian_bot (p : ℕ) : IsElemAbelian p (⊥ : Subgroup X) :=
  ⟨inferInstance, fun x hx => by rw [mem_bot.mp hx, one_pow]⟩

end CFSG.LocalAnalysis.RankThreeTheoremC

namespace CFSG.Quasithin.F6
open CFSG.Open

end CFSG.Quasithin.F6

namespace CFSG.LocalAnalysis.RankThreeTheoremC.KFactProofs.Campbell
open CFSG.Open
open Subgroup
open scoped Pointwise

public theorem sqtkRank_card_pow {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime)
    {E : Subgroup G} (hE : IsElemAbelian p E) : ∃ m : ℕ, Nat.card E = p ^ m := by
  have : Fact p.Prime := ⟨hp⟩
  refine IsPGroup.exists_card_eq ?_
  intro g
  refine ⟨1, Subtype.ext ?_⟩
  simpa using hE.2 g g.2

end CFSG.LocalAnalysis.RankThreeTheoremC.KFactProofs.Campbell

namespace CFSG.ComponentClassification.GMS78
open Subgroup
open CFSG.Open
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem isElemAbelian_map_mulAutConj {F : Subgroup G} (hF : IsElemAbelian 2 F) (g : G) :
    IsElemAbelian 2 (F.map (MulAut.conj g).toMonoidHom) := by
  refine ⟨⟨⟨fun a b => Subtype.ext ?_⟩⟩, fun y hy => ?_⟩
  · obtain ⟨a', ha', ha'e⟩ := mem_map.mp a.2
    obtain ⟨b', hb', hb'e⟩ := mem_map.mp b.2
    have hc' : a' * b' = b' * a' := congrArg Subtype.val (hF.1.is_comm.comm ⟨a', ha'⟩ ⟨b', hb'⟩)
    show (a : G) * b = b * a
    rw [← ha'e, ← hb'e, ← map_mul, ← map_mul, hc']
  · obtain ⟨a, ha, rfl⟩ := mem_map.mp hy
    rw [← map_pow, hF.2 a ha, map_one]

end CFSG.ComponentClassification.GMS78

namespace CFSG.LocalAnalysis.GLTheoremB.MovingAround.AltInputs2
open CFSG.Open
open Subgroup
open scoped Pointwise
variable {X : Type} {Y : Type} [Group X] [Group Y]

public theorem _root_.CFSG.RankThree.PartTwo.Sec18.isElemAbelian_of_ker_trivial {p : ℕ} (f : X →* Y) {E : Subgroup X}
    (hinj : ∀ x ∈ E, f x = 1 → x = 1) (hE : IsElemAbelian p (E.map f)) :
    IsElemAbelian p E := by
  have hcomm : ∀ x ∈ E, ∀ z ∈ E, x * z = z * x := by
    intro x hx z hz
    have h1 : f x * f z = f z * f x :=
      congrArg Subtype.val
        (hE.1.is_comm.comm ⟨f x, Subgroup.mem_map_of_mem f hx⟩ ⟨f z, Subgroup.mem_map_of_mem f hz⟩)
    have h2 : f (x * z) = f (z * x) := by rw [map_mul, map_mul]; exact h1
    have h3 : (z * x)⁻¹ * (x * z) = 1 :=
      hinj _ (E.mul_mem (E.inv_mem (E.mul_mem hz hx)) (E.mul_mem hx hz))
        (by rw [map_mul, map_inv, h2, inv_mul_cancel])
    exact (inv_mul_eq_one.1 h3).symm
  refine ⟨IsMulCommutative.of_comm fun a b => Subtype.ext (hcomm a.1 a.2 b.1 b.2), fun x hx => ?_⟩
  have hfp : f (x ^ p) = 1 := by
    rw [map_pow]
    exact hE.2 _ (Subgroup.mem_map_of_mem f hx)
  exact hinj _ (E.pow_mem hx p) hfp

end CFSG.LocalAnalysis.GLTheoremB.MovingAround.AltInputs2

namespace CFSG.LocalAnalysis.RankThreeUC
open CFSG.Open
open Subgroup
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.LocalAnalysis.RankThreeTheoremC.a7r_isElemAbelian_of_le {D V : Subgroup G} (hV : IsElemAbelian 2 V) (h : D ≤ V) :
    IsElemAbelian 2 D := by
  refine ⟨⟨⟨fun a b => ?_⟩⟩, fun x hx => hV.2 x (h hx)⟩
  have hcomm := hV.1.is_comm.comm ⟨a, h a.2⟩ ⟨b, h b.2⟩
  exact Subtype.ext (by simpa using congrArg Subtype.val hcomm)

end CFSG.LocalAnalysis.RankThreeUC

namespace CFSG.GH74.Uniqueness.Sec165
open Subgroup
open scoped commutatorElement
variable {X : Type} [Group X] [Finite X]

omit [Finite X] in
public theorem isElemAbelian_zpowers_two {x : X} (hx : orderOf x = 2) :
    Open.IsElemAbelian 2 (zpowers x) := by
  have hx2 : x ^ 2 = 1 := by rw [← hx]; exact pow_orderOf_eq_one x
  refine ⟨⟨⟨fun a b => Subtype.ext ?_⟩⟩, fun y hy => ?_⟩
  · obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.mp a.2
    obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp b.2
    rw [Subgroup.coe_mul, Subgroup.coe_mul, ← hi, ← hj]
    exact (Commute.zpow_zpow_self x i j).eq
  · obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hx2, one_zpow]

end CFSG.GH74.Uniqueness.Sec165

namespace CFSG.HardMathSupport.Timmesfeld.Balance
open CFSG
open CFSG.Open
variable {G : Type*} [Group G] [Finite G] {p : ℕ}

omit [Finite G] in
public theorem _root_.CFSG.LocalAnalysis.UniquenessCase.UC6.isElemAbelian_subgroupOf_uc6 {H E : Subgroup G} (hEH : E ≤ H) (hel : IsElemAbelian p E) :
    IsElemAbelian p (E.subgroupOf H) := by
  refine ⟨?_, fun x hx => Subtype.ext (by simpa using hel.2 (x : G) hx)⟩
  have e := Subgroup.subgroupOfEquivOfLe hEH
  have hc := hel.1
  exact ⟨⟨fun a b => e.injective (by
    have := hc.is_comm.comm (e a) (e b)
    simpa using this)⟩⟩

end CFSG.HardMathSupport.Timmesfeld.Balance

namespace CFSG.KC.BM.E35Group
open CFSG.Open
variable {G : Type*} [Group G]

public theorem _root_.CFSG.QuasithinUnique.A5.C25.isElemAbelian_map_subtype_gen {p : ℕ} {C : Subgroup G} {E : Subgroup C}
    (hE : IsElemAbelian p E) : IsElemAbelian p (E.map C.subtype) := by
  obtain ⟨hc, hp⟩ := hE
  refine ⟨⟨⟨fun a b => Subtype.ext ?_⟩⟩, ?_⟩
  · obtain ⟨_, x, hx, rfl⟩ := a
    obtain ⟨_, y, hy, rfl⟩ := b
    exact congrArg (fun t : E => ((t : C) : G)) (hc.is_comm.comm ⟨x, hx⟩ ⟨y, hy⟩)
  · rintro _ ⟨x, hx, rfl⟩
    exact congrArg Subtype.val (hp x hx)

end CFSG.KC.BM.E35Group

namespace CFSG.LocalAnalysis.GLTheoremA.H1017
open CFSG.Open
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem isElemAbelian_bot_three : IsElemAbelian 3 (⊥ : Subgroup G) :=
  ⟨⟨⟨fun a b => Subtype.ext (by simp [Subgroup.mem_bot.1 a.2, Subgroup.mem_bot.1 b.2])⟩⟩,
    fun y hy => by rw [Subgroup.mem_bot.1 hy, one_pow]⟩

end CFSG.LocalAnalysis.GLTheoremA.H1017

namespace CFSG.LocalAnalysis.GLTheoremA.H1017
open CFSG.Open

public theorem pureB_isElemAbelian_range {G K : Type*} [Group G] [Group K] {D : Subgroup G}
    (hD : IsElemAbelian 3 D) (f : D →* K) : IsElemAbelian 3 f.range := by
  have := hD.1
  refine ⟨Subgroup.range_isMulCommutative f, ?_⟩
  rintro _ ⟨d, rfl⟩
  rw [← map_pow, show d ^ 3 = 1 from Subtype.ext (by simpa using hD.2 d d.2), map_one]

end CFSG.LocalAnalysis.GLTheoremA.H1017

namespace CFSG.LocalAnalysis.RankThreeUC.S15.K37H
open CFSG.Open
variable {X : Type} [Group X] [Finite X]

public theorem _root_.CFSG.LocalAnalysis.RankThreeTheoremC.final62x_le_pRank {p k : ℕ} (hp : 1 < p) {H E : Subgroup X} (hEH : E ≤ H)
    (hE : IsElemAbelian p E) (hk : Nat.card E = p ^ k) : k ≤ CFSG.Open.pRank p H := by
  unfold CFSG.Open.pRank
  refine le_csSup ⟨Nat.card X, fun m ⟨F, _, _, hF⟩ => ?_⟩ ⟨E, hEH, hE, hk⟩
  have h1 : p ^ m ≤ Nat.card X := hF ▸ Subgroup.card_le_card_group F
  exact (Nat.lt_pow_self hp).le.trans h1

end CFSG.LocalAnalysis.RankThreeUC.S15.K37H

namespace CFSG.HardMathSupport.Solomon.UniquenessMaximal
open CFSG.Open
open scoped commutatorElement
set_option linter.unusedSectionVars false
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.RankThree.PartTwo.Sec15.Liebeck159.hessImg_isElemAbelian {E : Subgroup G} (hc : ∀ x ∈ E, ∀ y ∈ E, x * y = y * x)
    (he : ∀ x ∈ E, x ^ 3 = 1) : IsElemAbelian 3 E :=
  ⟨isMulCommutative_iff.2 fun a b => Subtype.ext (hc a a.2 b b.2), he⟩

end CFSG.HardMathSupport.Solomon.UniquenessMaximal

namespace CFSG.HardMathSupport.Dickson.I271.Amb
open CFSG.Open
variable {X : Type} [Group X] [Finite X]

end CFSG.HardMathSupport.Dickson.I271.Amb

namespace CFSG.LocalAnalysis.GLTheoremA.Y10F
open CFSG.Open
open scoped Pointwise
variable {X : Type} [Group X]

public theorem _root_.CFSG.LocalAnalysis.RankThreeTheoremC.le_pRank_of_isElemAbelian' [Finite X] {p : ℕ} (hp : 1 < p) {H E : Subgroup X} (hEH : E ≤ H)
    (hE : IsElemAbelian p E) {k : ℕ} (hk : Nat.card E = p ^ k) : k ≤ CFSG.Open.pRank p H := by
  apply le_csSup
  · refine ⟨Nat.card X, ?_⟩
    rintro k' ⟨E', -, -, hc⟩
    have h1 : p ^ k' ≤ Nat.card X := hc ▸ Subgroup.card_le_card_group E'
    exact (Nat.lt_pow_self hp).le.trans h1
  · exact ⟨E, hEH, hE, hk⟩

end CFSG.LocalAnalysis.GLTheoremA.Y10F

namespace CFSG.LocalAnalysis.GLTheoremB.MovingAround
open CFSG.Open
variable {G : Type} [Group G] [Finite G]

public theorem l1110_card_eq_pow_pRank {p : ℕ} [Fact p.Prime] {E : Subgroup G} (hE : IsElemAbelian p E) :
    Nat.card E = p ^ CFSG.Open.pRank p E := by
  have hpg : IsPGroup p E := by
    rw [IsPGroup.iff_orderOf]
    rintro ⟨g, hg⟩
    have hd : orderOf g ∣ p := orderOf_dvd_of_pow_eq_one (hE.2 g hg)
    rw [Subgroup.orderOf_mk]
    rcases (Nat.dvd_prime (Fact.out : p.Prime)).1 hd with h1 | h1
    · exact ⟨0, by rw [h1, pow_zero]⟩
    · exact ⟨1, by rw [h1, pow_one]⟩
  obtain ⟨n, hn⟩ := (IsPGroup.iff_card).1 hpg
  unfold CFSG.Open.pRank
  have hgr : IsGreatest {k | ∃ F : Subgroup G, F ≤ E ∧ IsElemAbelian p F ∧ Nat.card F = p ^ k} n := by
    refine ⟨⟨E, le_rfl, hE, hn⟩, ?_⟩
    rintro k ⟨F, hFE, -, hFk⟩
    have hle : p ^ k ≤ p ^ n := by
      rw [← hFk, ← hn]
      exact Subgroup.card_le_of_le hFE
    exact (Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt).1 hle
  rw [hgr.csSup_eq, hn]

end CFSG.LocalAnalysis.GLTheoremB.MovingAround

namespace CFSG.HardMathSupport.Solomon.Coordinator.ChevQ.Bal209TwoAux
open CFSG.Open
variable {G : Type} [Group G] [Finite G]

end CFSG.HardMathSupport.Solomon.Coordinator.ChevQ.Bal209TwoAux

namespace CFSG.OddStandard.SmallF3.Omega

public lemma isElemAbelian_of_le_up4 {G : Type*} [Group G] {E : Subgroup G}
    (hE : CFSG.Open.IsElemAbelian 2 E) {H : Subgroup G} (hH : H ≤ E) :
    CFSG.Open.IsElemAbelian 2 H := by
  refine ⟨?_, ?_⟩
  · rw [isMulCommutative_iff]
    intro a b
    apply Subtype.ext
    simpa using isMulCommutative_iff.mp hE.1 ⟨a, hH a.2⟩ ⟨b, hH b.2⟩
  · intro x hx
    exact hE.2 x (hH hx)

end CFSG.OddStandard.SmallF3.Omega

namespace CFSG.LocalAnalysis.GLTheoremB.MovingAround.Lemma1114
open CFSG.Open
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

end CFSG.LocalAnalysis.GLTheoremB.MovingAround.Lemma1114

namespace CFSG.LocalAnalysis.UniquenessCase.UCK.Insp
open CFSG.Open
variable {A : Type*} {B : Type*} [Group A] [Group B]

public theorem _root_.CFSG.StandardType.ExcFrames.isElemAbelian_map_frame {p : ℕ} (f : A →* B) {E : Subgroup A} (hE : IsElemAbelian p E) :
    IsElemAbelian p (E.map f) := by
  obtain ⟨hc, hp⟩ := hE
  refine ⟨inferInstance, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  rw [← map_pow, hp x hx, map_one]

end CFSG.LocalAnalysis.UniquenessCase.UCK.Insp

namespace CFSG.LocalAnalysis.GLTheoremA.KD264Lie.X1Sp
open CFSG.Open

public theorem _root_.CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8.k1566l2b_isElemAbelian_map {G H : Type*} [Group G] [Group H] (p : ℕ) (φ : G →* H)
    {E : Subgroup G} (hE : IsElemAbelian p E) : IsElemAbelian p (E.map φ) := by
  obtain ⟨hcomm, hexp⟩ := hE
  refine ⟨⟨⟨fun a b => ?_⟩⟩, ?_⟩
  · apply Subtype.ext
    obtain ⟨x, hx, hxa⟩ := Subgroup.mem_map.1 a.2
    obtain ⟨y, hy, hyb⟩ := Subgroup.mem_map.1 b.2
    change (a : H) * (b : H) = (b : H) * (a : H)
    rw [← hxa, ← hyb, ← map_mul, ← map_mul]
    congr 1
    have hc : (⟨x, hx⟩ : E) * ⟨y, hy⟩ = ⟨y, hy⟩ * ⟨x, hx⟩ := hcomm.is_comm.comm _ _
    exact congrArg Subtype.val hc
  · intro z hz
    obtain ⟨z', hz', rfl⟩ := Subgroup.mem_map.1 hz
    rw [← map_pow, hexp z' hz', map_one]

end CFSG.LocalAnalysis.GLTheoremA.KD264Lie.X1Sp

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Open
open Subgroup
open scoped commutatorElement Pointwise IsMulCommutative

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.LocalAnalysis.GLTheoremA
open CFSG.Open
variable {Y : Type} [Group Y]

end CFSG.LocalAnalysis.GLTheoremA

namespace CFSG.Open

public theorem relPPrimeCore_map_le_of_injective {A B : Type*} [Group A] [Group B] (f : A →* B)
    (hf : Function.Injective f) (H : Subgroup A) (p : ℕ) :
    (relPPrimeCore p H).map f ≤ relPPrimeCore p (H.map f) := by
  rw [Subgroup.map_le_iff_le_comap]
  apply sSup_le
  rintro N ⟨hNH, hN, hcop⟩
  rw [← Subgroup.map_le_iff_le_comap]
  apply le_sSup
  refine ⟨Subgroup.map_mono hNH, ?_, ?_⟩
  · rw [Subgroup.normal_subgroupOf_iff (Subgroup.map_mono hNH)]
    rintro _ _ ⟨n, hn, rfl⟩ ⟨k, hk, rfl⟩
    have hnorm := (Subgroup.normal_subgroupOf_iff hNH).mp hN n k hn hk
    exact ⟨k * n * k⁻¹, hnorm, by simp⟩
  · rw [Subgroup.card_map_of_injective hf]
    exact hcop

end CFSG.Open

namespace CFSG.LocalAnalysis.EvenBN.Tits.N.P2b
open Subgroup
open CFSG.Open
variable {G : Type*} [Group G]

public theorem elemAb_of {D : Subgroup G} (hc : ∀ a ∈ D, ∀ b ∈ D, a * b = b * a)
    (h2 : ∀ a ∈ D, a * a = 1) : IsElemAbelian 2 D :=
  ⟨⟨⟨fun a b => Subtype.ext (hc a a.2 b b.2)⟩⟩, fun x hx => by rw [pow_two]; exact h2 x hx⟩

end CFSG.LocalAnalysis.EvenBN.Tits.N.P2b

namespace CFSG.Quasithin.A10
open CFSG.Open

public theorem _root_.CFSG.LocalAnalysis.GLTheoremA.I107X2.isElemAbelian_two_of_comm_sq {X : Type*} [Group X] (F : Subgroup X)
    (hc : ∀ x ∈ F, ∀ y ∈ F, x * y = y * x) (hs : ∀ x ∈ F, x * x = 1) : IsElemAbelian 2 F :=
  ⟨⟨⟨fun x y => Subtype.ext (hc x x.2 y y.2)⟩⟩, fun x hx => by rw [pow_two]; exact hs x hx⟩

end CFSG.Quasithin.A10

namespace CFSG.LocalAnalysis.GLTheoremB.MovingAround.Lemma1312b
open CFSG.Open
open scoped Pointwise
variable {G : Type} [Group G] [Finite G] {p : ℕ} {E : Subgroup G}

public theorem _root_.CFSG.LocalAnalysis.RankThreeUC.S15.two_le_pRank_centralizer_aux_card_pow {p : ℕ} (hp : p.Prime) {E : Subgroup G} (hE : IsElemAbelian p E) :
    ∃ k : ℕ, Nat.card E = p ^ k := by
  have : Fact p.Prime := ⟨hp⟩
  have hPg : IsPGroup p ↥E := fun g => ⟨1, Subtype.ext (by simpa using hE.2 g g.2)⟩
  exact hPg.exists_card_eq

end CFSG.LocalAnalysis.GLTheoremB.MovingAround.Lemma1312b

namespace CFSG.RankThree.PartTwo.Late
open CFSG
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem kmTwo_commute {H : Subgroup G} {p : ℕ} (hH : CFSG.Open.IsElemAbelian p H)
    {a b : G} (ha : a ∈ H) (hb : b ∈ H) : a * b = b * a :=
  congrArg Subtype.val (hH.1.is_comm.comm ⟨a, ha⟩ ⟨b, hb⟩)

end CFSG.RankThree.PartTwo.Late

namespace CFSG.StandardType.Line63.H5

public theorem _root_.CFSG.HardMathSupport.Solomon.Coordinator.c25_isPGroup_of_elemAbelian {X : Type*} [Group X] {E : Subgroup X}
    (hE : CFSG.Open.IsElemAbelian 3 E) : IsPGroup 3 E :=
  fun g => ⟨1, Subtype.ext (by simpa using hE.2 g g.2)⟩

end CFSG.StandardType.Line63.H5

namespace CFSG.AGLEmbedding
open CFSG.Open
open scoped Pointwise
variable {Y : Type*} [Group Y] [Finite Y]

omit [Finite Y] in
public theorem _root_.CFSG.AGLEmbedding.d1_isElemAbelian_sup_of_le_centralizer {p : ℕ} {A B : Subgroup Y}
    (hA : IsElemAbelian p A) (hB : IsElemAbelian p B)
    (hAB : A ≤ Subgroup.centralizer (B : Set Y)) : IsElemAbelian p (A ⊔ B) := by
  have hAA : A ≤ Subgroup.centralizer (A : Set Y) :=
    Subgroup.le_centralizer_iff_isMulCommutative.mpr hA.1
  have hBB : B ≤ Subgroup.centralizer (B : Set Y) :=
    Subgroup.le_centralizer_iff_isMulCommutative.mpr hB.1
  have hBA : B ≤ Subgroup.centralizer (A : Set Y) := Subgroup.le_centralizer_iff.mp hAB
  refine ⟨Subgroup.le_centralizer_iff_isMulCommutative.mp (sup_le ?_ ?_), fun x hx => ?_⟩
  · exact Subgroup.le_centralizer_iff.mp (sup_le hAA hBA)
  · exact Subgroup.le_centralizer_iff.mp (sup_le hAB hBB)
  · have hx' : x ∈ ((A : Set Y) * (B : Set Y)) := by
      rw [← Subgroup.coe_mul_of_left_le_normalizer_right A B
        (hAB.trans (Subgroup.centralizer_le_normalizer _))]
      exact hx
    obtain ⟨a, ha, b, hb, rfl⟩ := hx'
    have hc : Commute a b := (Subgroup.mem_centralizer_iff.mp (hAB ha) b hb).symm
    rw [hc.mul_pow, hA.2 a ha, hB.2 b hb, one_mul]

end CFSG.AGLEmbedding

namespace CFSG.Quasithin
open DihedralGroup
variable {n : ℕ} [NeZero n]

omit [NeZero n] in
public theorem sr_conj_r (j i : ZMod n) : sr j * r i * (sr j)⁻¹ = (r i)⁻¹ := by
  simp only [inv_sr, sr_mul_r, sr_mul_sr, inv_r]
  congr 1
  ring

end CFSG.Quasithin

namespace CFSG.ClassicalGroups.PCoreSection
open CFSG.Open
variable {G : Type*} [Group G]

public theorem _root_.CFSG.ASVolI.ChH.le_pCoreOf_of_isPGroup_normal {p : ℕ} {X N : Subgroup G} (hNX : N ≤ X)
    (hn : ∀ x ∈ X, ∀ y ∈ N, x * y * x⁻¹ ∈ N) (hp : IsPGroup p N) : N ≤ pCoreOf p X := by
  have hnorm : (N.subgroupOf X).Normal :=
    (Subgroup.normal_subgroupOf_iff hNX).2 fun h k hh hk => hn k hk h hh
  have hp' : IsPGroup p (N.subgroupOf X) := hp.of_equiv (Subgroup.subgroupOfEquivOfLe hNX).symm
  have hle : N.subgroupOf X ≤ CFSG.pCore p ↥X := le_sSup ⟨hnorm, hp'⟩
  intro x hx
  exact ⟨⟨x, hNX hx⟩, hle (show (⟨x, hNX hx⟩ : ↥X) ∈ N.subgroupOf X from hx), rfl⟩

end CFSG.ClassicalGroups.PCoreSection

namespace CFSG.GH74.GLS.Stage2.Signalizer.Odd87
open Subgroup
open CFSG
open scoped commutatorElement Pointwise
variable {G : Type} [Group G]

public theorem isElemAbelian_of_isKleinFour {V : Subgroup G} (h : IsKleinFour ↥V) :
    CFSG.Open.IsElemAbelian 2 V := by
  refine ⟨h.isMulCommutative, fun x hx => ?_⟩
  have h1 := Monoid.pow_exponent_eq_one (⟨x, hx⟩ : ↥V)
  rw [h.exponent_two] at h1
  exact congrArg Subtype.val h1

end CFSG.GH74.GLS.Stage2.Signalizer.Odd87

namespace CFSG.RankThree.GF2n.Stroth80
open Subgroup
open CFSG
open CFSG.Open
open scoped commutatorElement

end CFSG.RankThree.GF2n.Stroth80

namespace CFSG.LocalAnalysis.GLTheoremA.S8.L84

public theorem _root_.CFSG.LocalAnalysis.GLTheoremA.S11.y10xD_pRank_le_card {G : Type} [Group G] [Finite G] {p : ℕ} (hp : p.Prime) (H : Subgroup G) :
    CFSG.Open.pRank p H ≤ Nat.card G := by
  unfold CFSG.Open.pRank
  apply csSup_le
  · refine ⟨0, ⊥, bot_le, ?_, ?_⟩
    · refine ⟨isMulCommutative_iff.2 (fun a b => Subtype.ext ?_), fun x hx => ?_⟩
      · show (a : G) * b = b * a
        rw [Subgroup.mem_bot.1 a.2, Subgroup.mem_bot.1 b.2]
      · rw [Subgroup.mem_bot.1 hx, one_pow]
    · simp
  · rintro m ⟨E', -, -, hm⟩
    have h1 : p ^ m ≤ Nat.card G := by
      rw [← hm]
      exact Subgroup.card_le_card_group E'
    exact le_trans (Nat.le_of_lt (Nat.lt_pow_self hp.one_lt)) h1

end CFSG.LocalAnalysis.GLTheoremA.S8.L84

namespace CFSG.LocalAnalysis.RankThreeTheoremC.GL83P3A6Off
open CFSG.Open
open Subgroup
open scoped Pointwise
variable {G : Type} [Group G]

public theorem _root_.CFSG.LocalAnalysis.GLTheoremB.MovingAround.l1110_isElemAbelian_of_le {p : ℕ} {A B : Subgroup G} (hA : IsElemAbelian p A) (hBA : B ≤ A) :
    IsElemAbelian p B := by
  have := hA.1
  exact ⟨IsMulCommutative.of_setLike_mul_comm fun a ha b hb =>
    setLike_mul_comm (hBA ha) (hBA hb), fun z hz => hA.2 z (hBA hz)⟩

end CFSG.LocalAnalysis.RankThreeTheoremC.GL83P3A6Off

namespace CFSG.Quasithin.Fan86.Model
open CFSG.Open
variable {G : Type*} [Group G]

public theorem _root_.CFSG.Quasithin.S1421NS.val_mem_pCoreOf_two_iff_mem_pCore_two (L : Subgroup G) (x : ↥L) :
    (x : G) ∈ pCoreOf 2 L ↔ x ∈ Open.pCore 2 ↥L := by
  unfold pCoreOf
  constructor
  · rintro ⟨y, hy, hyx⟩
    exact (Subtype.ext hyx : y = x) ▸ hy
  · intro hx
    exact ⟨x, hx, rfl⟩

end CFSG.Quasithin.Fan86.Model

namespace CFSG.LocalAnalysis.GLTheoremA.I2611
open CFSG.Open
open scoped commutatorElement
variable {X : Type} [Group X] [Finite X]

end CFSG.LocalAnalysis.GLTheoremA.I2611

namespace CFSG.ASVolI
open CFSG.Open
variable {M : Type} {N : Type} [Group M] [Group N]

public theorem burnsideB46_p3_isElemAbelian_map {φ : M →* N} {A : Subgroup M}
    (h : IsElemAbelian 2 A) : IsElemAbelian 2 (A.map φ) := by
  obtain ⟨hc, hx⟩ := h
  refine ⟨⟨⟨fun a b => ?_⟩⟩, ?_⟩
  · obtain ⟨x, hx', hxa⟩ := a.2
    obtain ⟨y, hy', hyb⟩ := b.2
    apply Subtype.ext
    change (a : N) * b = b * a
    rw [← hxa, ← hyb, ← map_mul, ← map_mul]
    congr 1
    exact congrArg Subtype.val (hc.is_comm.comm ⟨x, hx'⟩ ⟨y, hy'⟩)
  · rintro _ ⟨x, hx', rfl⟩
    rw [← map_pow, hx x hx', map_one]

end CFSG.ASVolI

namespace CFSG.LocalAnalysis.RankThreeUC.ProofSupport.ClauseBLayerAction

end CFSG.LocalAnalysis.RankThreeUC.ProofSupport.ClauseBLayerAction

namespace CFSG.Quasithin.F53.Stellmacher.S29.S29Step6
open CFSG.Open
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.Timmesfeld.Bridge.Asc72.commute_of_mem_isElemAbelian {E : Subgroup G} (hE : IsElemAbelian 2 E) {x y : G} (hx : x ∈ E)
    (hy : y ∈ E) : Commute x y :=
  congrArg Subtype.val (hE.1.is_comm.comm ⟨x, hx⟩ ⟨y, hy⟩)

end CFSG.Quasithin.F53.Stellmacher.S29.S29Step6

namespace CFSG.AGLEmbedding
open CFSG.Open

public theorem isElemAbelian_of_equiv_le {p : ℕ} {G H : Type*} [Group G] [Group H] {U : Subgroup H}
    (hU : IsElemAbelian p U) {D : Subgroup H} (hDU : D ≤ U) {D₀ : Subgroup G} (f : D₀ ≃* D) :
    IsElemAbelian p D₀ := by
  refine ⟨⟨⟨fun y z => ?_⟩⟩, fun y hy => ?_⟩
  · apply f.injective
    rw [map_mul, map_mul]
    have := hU.1.is_comm.comm ⟨(f y : H), hDU (f y).2⟩ ⟨(f z : H), hDU (f z).2⟩
    have h := congrArg Subtype.val this
    exact Subtype.ext h
  · have h1 := hU.2 (f ⟨y, hy⟩ : H) (hDU (f ⟨y, hy⟩).2)
    have h2 : f ((⟨y, hy⟩ : D₀) ^ p) = f 1 := by
      rw [map_pow, map_one]
      exact Subtype.ext (by simpa using h1)
    have h3 := f.injective h2
    simpa using congrArg Subtype.val h3

end CFSG.AGLEmbedding

namespace CFSG.Quasithin

public theorem _root_.CFSG.AGLEmbedding.BlockCyc.not_isCyclic_of_isElemAbelian_sq {G : Type*} [Group G] {E : Subgroup G}
    (hE : CFSG.Open.IsElemAbelian 3 E) (hcard : Nat.card E = 3 ^ 2) : ¬ IsCyclic E := by
  intro hcyc
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := E)
  have h3 : g ^ 3 = 1 :=
    Subtype.ext (by rw [SubgroupClass.coe_pow, OneMemClass.coe_one]; exact hE.2 _ g.2)
  have hdvd := orderOf_dvd_of_pow_eq_one h3
  rw [hg, hcard] at hdvd
  exact absurd hdvd (by decide)

end CFSG.Quasithin

namespace CFSG

public theorem sq_eq_one_of_mem_center_SL {F : Type*} [Field F]
    {A : Matrix.SpecialLinearGroup (Fin 2) F}
    (hA : A ∈ Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) F)) : A ^ 2 = 1 := by
  obtain ⟨r, hr, hrx⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hA
  have hr2 : r * r = 1 := by simpa [pow_two] using hr
  apply Subtype.ext
  rw [pow_two, Matrix.SpecialLinearGroup.coe_mul, ← hrx, ← map_mul, hr2, map_one]
  rfl

end CFSG

namespace CFSG.LocalAnalysis.GLTheoremB.Prop95Parts.Input18
open CFSG.Open
variable {X : Type} [Group X] [Finite X]

omit [Finite X] in
public theorem _root_.CFSG.OddStandard.SmallF3.FritzII.fzc_le_pCoreOf_two {C N : Subgroup X} (hNC : N ≤ C)
    (hn : ∀ c ∈ C, ∀ x ∈ N, c * x * c⁻¹ ∈ N) (hN : IsPGroup 2 N) : N ≤ pCoreOf 2 C := by
  have hN'n : (N.subgroupOf C).Normal := ⟨fun n hn' g => Subgroup.mem_subgroupOf.2 (by
    have := hn (g : X) g.2 (n : X) (Subgroup.mem_subgroupOf.1 hn')
    simpa using this)⟩
  have hN'p : IsPGroup 2 (N.subgroupOf C) :=
    hN.of_equiv (Subgroup.subgroupOfEquivOfLe hNC).symm
  have hle : N.subgroupOf C ≤ CFSG.pCore 2 ↥C := le_sSup ⟨hN'n, hN'p⟩
  intro x hx
  exact ⟨⟨x, hNC hx⟩, hle (Subgroup.mem_subgroupOf.2 hx), rfl⟩

end CFSG.LocalAnalysis.GLTheoremB.Prop95Parts.Input18

namespace CFSG.Quasithin.H13.I1277
open CFSG.Open

public theorem pcore_max {G : Type} [Group G] (H : Subgroup G) {X : Subgroup G} (hXH : X ≤ H)
    (hXn : ∀ h ∈ H, ∀ x ∈ X, h * x * h⁻¹ ∈ X) (hX2 : IsPGroup 2 ↥X) : X ≤ pCoreOf 2 H := by
  have hnorm : (X.subgroupOf H).Normal := ⟨fun n hn g => by
    rw [Subgroup.mem_subgroupOf] at hn ⊢
    simpa using hXn (g : G) g.2 (n : G) hn⟩
  have hP2 : IsPGroup 2 ↥(X.subgroupOf H) :=
    hX2.of_equiv (Subgroup.subgroupOfEquivOfLe hXH).symm
  have hmem : X.subgroupOf H ∈ {K : Subgroup ↥H | K.Normal ∧ IsPGroup 2 ↥K} := ⟨hnorm, hP2⟩
  have hle : X.subgroupOf H ≤ CFSG.pCore 2 ↥H := le_sSup hmem
  intro x hx
  have hxH : x ∈ H := hXH hx
  have hmem' : (⟨x, hxH⟩ : H) ∈ X.subgroupOf H := Subgroup.mem_subgroupOf.mpr hx
  unfold pCoreOf
  exact Subgroup.mem_map.mpr ⟨⟨x, hxH⟩, hle hmem', rfl⟩

end CFSG.Quasithin.H13.I1277

namespace CFSG.LocalAnalysis.RankThreeTheoremC.GL83P3L28Aux
open CFSG.Open
open Subgroup
open scoped Pointwise
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.LocalAnalysis.UniquenessCase.UC22.uc22p22e_isElemAbelian_map {p : ℕ} {A : Subgroup G} (h : IsElemAbelian p A) (f : G →* G) :
    IsElemAbelian p (A.map f) := by
  have := h.1
  refine ⟨⟨⟨fun a b => ?_⟩⟩, ?_⟩
  · obtain ⟨u, hu, hua⟩ := a.2
    obtain ⟨v, hv, hvb⟩ := b.2
    apply Subtype.ext
    show (a : G) * b = b * a
    rw [← hua, ← hvb, ← map_mul, ← map_mul, setLike_mul_comm hu hv]
  · rintro _ ⟨u, hu, rfl⟩
    rw [← map_pow, h.2 u hu, map_one]

end CFSG.LocalAnalysis.RankThreeTheoremC.GL83P3L28Aux

namespace CFSG.RankThree.PartTwo.Sec4.HeringOF
open CFSG.Open

public theorem _root_.CFSG.AGLEmbedding.isElemAbelian_three_closure_of_pairwise {M : Type*} [Group M] {S : Set M}
    (hS : S.Pairwise Commute) (h3 : ∀ s ∈ S, s ^ 3 = 1) :
    IsElemAbelian 3 (Subgroup.closure S) := by
  have hcomm := Subgroup.isMulCommutative_closure hS
  refine ⟨hcomm, fun z hz => ?_⟩
  induction hz using Subgroup.closure_induction with
  | mem s hs => exact h3 s hs
  | one => exact one_pow 3
  | mul x y hx hy hx3 hy3 =>
    have hc : Commute x y := congrArg Subtype.val
      (hcomm.is_comm.comm (⟨x, hx⟩ : Subgroup.closure S) ⟨y, hy⟩)
    rw [hc.mul_pow, hx3, hy3, one_mul]
  | inv x hx hx3 =>
    rw [inv_pow, hx3, inv_one]

end CFSG.RankThree.PartTwo.Sec4.HeringOF

namespace CFSG.StandardType.TCResidual

public theorem ggU62_isElemAbelian_range {A J : Type*} [Group A] [Group J] (Φ : A →* J)
    (hcomm : ∀ x y : A, x * y = y * x) (hexp : ∀ x : A, x ^ 3 = 1) :
    CFSG.Open.IsElemAbelian 3 Φ.range := by
  refine ⟨⟨⟨fun a b => ?_⟩⟩, ?_⟩
  · obtain ⟨x, hx⟩ := MonoidHom.mem_range.mp a.2
    obtain ⟨y, hy⟩ := MonoidHom.mem_range.mp b.2
    apply Subtype.ext
    rw [Subgroup.coe_mul, Subgroup.coe_mul, ← hx, ← hy, ← map_mul, ← map_mul, hcomm x y]
  · intro z hz
    obtain ⟨x, rfl⟩ := MonoidHom.mem_range.mp hz
    rw [← map_pow, hexp x, map_one]

end CFSG.StandardType.TCResidual

namespace CFSG.LocalAnalysis.WeakClosure81.PSpOuter
open Subgroup
open CFSG.Open

public theorem mem_four' {G : Type*} [Group G] {E : Subgroup G} (hE : IsElemAbelian 2 E)
    (h4 : Nat.card E = 4) {x y z : G} (hx : x ∈ E) (hy : y ∈ E) (hz : z ∈ E) (hx1 : x ≠ 1)
    (hy1 : y ≠ 1) (hxy : x ≠ y) : z = 1 ∨ z = x ∨ z = y ∨ z = x * y := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨hz1, hzx, hzy, hzxy⟩ := hcon
  have hfin : Finite E := Nat.finite_of_card_ne_zero (by rw [h4]; norm_num)
  have hxx : x * x = 1 := by rw [← sq]; exact hE.2 x hx
  have hxy1 : x * y ≠ 1 := fun h => hxy (mul_left_cancel (hxx.trans h.symm))
  have hxyx : x * y ≠ x := fun h => hy1 (mul_eq_left.mp h)
  have hxyy : x * y ≠ y := fun h => hx1 (mul_eq_right.mp h)
  set S : Finset G := {1, x, y, x * y, z} with hS
  have hcard : S.card = 5 := by
    rw [hS, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp only [Finset.mem_singleton]; exact Ne.symm hzxy
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨Ne.symm hxyy, Ne.symm hzy⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hxy, Ne.symm hxyx, Ne.symm hzx⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨Ne.symm hx1, Ne.symm hy1, Ne.symm hxy1, Ne.symm hz1⟩
  have hsub : (S : Set G) ⊆ E := by
    intro w hw
    simp only [hS, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · exact E.one_mem
    · exact hx
    · exact hy
    · exact E.mul_mem hx hy
    · exact hz
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Set.ncard_coe_finset, hcard, ← Nat.card_coe_set_eq] at hle
  change 5 ≤ Nat.card E at hle
  omega

end CFSG.LocalAnalysis.WeakClosure81.PSpOuter

namespace CFSG.LocalAnalysis.GLTheoremA

public theorem _root_.CFSG.LocalAnalysis.GLTheoremA.S9.l94t_isElemAbelian_map {M N : Type} [Group M] [Group N] {p : ℕ} (f : M →* N) {E : Subgroup M}
    (hE : CFSG.Open.IsElemAbelian p E) : CFSG.Open.IsElemAbelian p (E.map f) := by
  obtain ⟨hc, he⟩ := hE
  refine ⟨⟨⟨fun a b => ?_⟩⟩, ?_⟩
  · obtain ⟨x, hx, hxa⟩ := Subgroup.mem_map.1 a.2
    obtain ⟨y, hy, hyb⟩ := Subgroup.mem_map.1 b.2
    apply Subtype.ext
    have := congrArg Subtype.val (hc.is_comm.comm ⟨x, hx⟩ ⟨y, hy⟩)
    simp only [Subgroup.coe_mul] at this
    show a.1 * b.1 = b.1 * a.1
    rw [← hxa, ← hyb, ← map_mul, ← map_mul, this]
  · intro z hz
    obtain ⟨x, hx, rfl⟩ := Subgroup.mem_map.1 hz
    rw [← map_pow, he x hx, map_one]

end CFSG.LocalAnalysis.GLTheoremA

namespace CFSG.LocalAnalysis.GLTheoremB.MovingAround.Lemma1211
open CFSG.Open
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem isElemAbelian_map_val {C : Subgroup G} {E : Subgroup ↥C}
    (hE : CFSG.Open.IsElemAbelian 3 E) : CFSG.Open.IsElemAbelian 3 (E.map C.subtype) := by
  refine ⟨⟨⟨fun a b => ?_⟩⟩, ?_⟩
  · obtain ⟨a', ha', ha'eq⟩ := Subgroup.mem_map.1 a.2
    obtain ⟨b', hb', hb'eq⟩ := Subgroup.mem_map.1 b.2
    apply Subtype.ext
    show (a : G) * (b : G) = (b : G) * (a : G)
    rw [← ha'eq, ← hb'eq, ← MonoidHom.map_mul, ← MonoidHom.map_mul]
    exact congrArg C.subtype (congrArg Subtype.val (hE.1.is_comm.comm (⟨a', ha'⟩ : E) ⟨b', hb'⟩))
  · intro x hx
    obtain ⟨x', hx', rfl⟩ := Subgroup.mem_map.1 hx
    rw [← MonoidHom.map_pow, hE.2 x' hx', map_one]

end CFSG.LocalAnalysis.GLTheoremB.MovingAround.Lemma1211

namespace CFSG.LocalAnalysis.GLTheoremA.I141F
open CFSG.Open
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.LocalAnalysis.GLTheoremB.MovingAround.l119_isElemAbelian_subgroupOf {p : ℕ} {E : Subgroup G} (hE : IsElemAbelian p E) (K : Subgroup G) :
    IsElemAbelian p (E.subgroupOf K) := by
  obtain ⟨hc, hpow⟩ := hE
  refine ⟨⟨⟨fun a b => ?_⟩⟩, fun a ha => ?_⟩
  · apply Subtype.ext
    apply Subtype.ext
    have key : (a : G) * (b : G) = (b : G) * (a : G) := by
      have h := hc.is_comm.comm (⟨(a : G), Subgroup.mem_subgroupOf.1 a.2⟩ : ↥E)
        ⟨(b : G), Subgroup.mem_subgroupOf.1 b.2⟩
      exact congrArg Subtype.val h
    exact key
  · apply Subtype.ext
    exact hpow (a : G) (Subgroup.mem_subgroupOf.1 ha)

end CFSG.LocalAnalysis.GLTheoremA.I141F

namespace CFSG.LocalAnalysis.GLTheoremA.KD264Lie
open CFSG.Open
variable {G : Type*} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.LocalAnalysis.GLTheoremA.KD264Lie.om_isElemAbelian_of_map_injective {H : Type*} [Group H] {p : ℕ} (f : G →* H)
    (hf : Function.Injective f) {E : Subgroup G} (h : IsElemAbelian p (E.map f)) :
    IsElemAbelian p E := by
  obtain ⟨hcomm, hexp⟩ := h
  refine ⟨⟨⟨fun a b => ?_⟩⟩, fun x hx => ?_⟩
  · apply Subtype.ext
    apply hf
    have hc : f a.1 * f b.1 = f b.1 * f a.1 := by
      have := hcomm.is_comm.comm (⟨f a.1, Subgroup.mem_map_of_mem f a.2⟩ :
        ↥(E.map f)) ⟨f b.1, Subgroup.mem_map_of_mem f b.2⟩
      exact congrArg Subtype.val this
    rw [Subgroup.coe_mul, Subgroup.coe_mul, map_mul, map_mul]
    exact hc
  · apply hf
    rw [map_pow, map_one]
    exact hexp (f x) (Subgroup.mem_map_of_mem f hx)

end CFSG.LocalAnalysis.GLTheoremA.KD264Lie

namespace CFSG.LocalAnalysis.GLTheoremA.CatB
open CFSG.Open
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.LocalAnalysis.RankThreeTheoremC.thg_isElemAbelian_subgroupOf {p : ℕ} {E L : Subgroup G} (hE : IsElemAbelian p E) :
    IsElemAbelian p (E.subgroupOf L) := by
  have := hE.1
  refine ⟨⟨⟨fun a b => ?_⟩⟩, fun x hx => ?_⟩
  · apply Subtype.ext
    apply Subtype.ext
    have h := mul_comm' (⟨(a : G), a.2⟩ : E) ⟨(b : G), b.2⟩
    exact congrArg (fun z : ↥E => (z : G)) h
  · apply Subtype.ext
    have := hE.2 (x : G) hx
    simpa using this

end CFSG.LocalAnalysis.GLTheoremA.CatB

namespace CFSG.LocalAnalysis.GLTheoremB.MovingAround
open CFSG.Open
open scoped MatrixGroups
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem le_centralizer_of_comm' {p : ℕ} {X D : Subgroup G} (hX : CFSG.Open.IsElemAbelian p X)
    (hDX : D ≤ X) : X ≤ Subgroup.centralizer (D : Set G) := by
  intro x hx
  rw [Subgroup.mem_centralizer_iff]
  intro d hd
  exact congrArg Subtype.val (hX.1.is_comm.comm ⟨d, hDX hd⟩ ⟨x, hx⟩)

end CFSG.LocalAnalysis.GLTheoremB.MovingAround

namespace CFSG.LocalAnalysis.UniquenessCase.UC6S846

public theorem _root_.CFSG.RankThree.PartTwo.Sec13.F135Last.lift_card_map_of_disjoint {H K : Type*} [Group H] [Group K] (f : H →* K) (Q : Subgroup H)
    (hQ : Disjoint Q f.ker) : Nat.card (Q.map f) = Nat.card Q := by
  have hinj : Function.Injective (f.domRestrict Q) := by
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro x hx
    have hx1 : (x : H) ∈ f.ker := hx
    have := Subgroup.disjoint_def.1 hQ x.2 hx1
    exact Subtype.ext this
  have h := Nat.card_congr (MonoidHom.ofInjective hinj).toEquiv
  rw [MonoidHom.domRestrict_range] at h
  exact h.symm

end CFSG.LocalAnalysis.UniquenessCase.UC6S846

namespace CFSG.OddStandard.SmallF3.HarrisU33.S4B
open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public lemma _root_.CFSG.Quasithin.S153D.isElemAbelian_mono_152 {p : ℕ} {E E₀ : Subgroup G}
    (hE₀ : CFSG.Open.IsElemAbelian p E₀) (hEE₀ : E ≤ E₀) :
    CFSG.Open.IsElemAbelian p E := by
  refine ⟨IsMulCommutative.of_comm fun x y => Subtype.ext ?_,
    fun x hx => hE₀.2 x (hEE₀ hx)⟩
  have : IsMulCommutative ↥E₀ := hE₀.1
  exact congrArg (Subtype.val : ↥E₀ → G) (mul_comm' (⟨(x : G), hEE₀ x.2⟩ : ↥E₀)
    (⟨(y : G), hEE₀ y.2⟩ : ↥E₀))

end CFSG.OddStandard.SmallF3.HarrisU33.S4B

namespace CFSG.HardMathSupport.Solomon.LocalBalance
open CFSG.Open

public theorem card_le_of_isCyclic_of_isElemAbelian {G : Type*} [Group G] [Finite G] {p : ℕ} {E : Subgroup G}
    (hE : IsElemAbelian p E) (hp : 0 < p) (hc : IsCyclic E) : Nat.card E ≤ p := by
  have h1 : Monoid.exponent ↥E = Nat.card E := IsCyclic.exponent_eq_card
  have h2 : Monoid.exponent ↥E ∣ p :=
    Monoid.exponent_dvd_of_forall_pow_eq_one fun x => Subtype.ext (by simpa using hE.2 x x.2)
  rw [← h1]
  exact Nat.le_of_dvd hp h2

end CFSG.HardMathSupport.Solomon.LocalBalance

namespace CFSG.LocalAnalysis.UniquenessCase.UC22.P22s
open CFSG.Open
open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.QuasithinUnique.Setup.Lift.map_pCore_eq_pCoreOf (H : Subgroup G) : (CFSG.pCore 2 ↥H).map H.subtype = CFSG.Open.pCoreOf 2 H := rfl

end CFSG.LocalAnalysis.UniquenessCase.UC22.P22s

namespace CFSG.OddStandard.SmallF3.HarrisU33.S4B
open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.QuasithinUnique.A5.zpowers_isElemAbelian {a : G} (ha : a * a = 1) :
    CFSG.Open.IsElemAbelian 2 (zpowers a) := by
  refine ⟨inferInstance, ?_⟩
  intro x hx
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
  have h2 : a ^ (2 : ℤ) = 1 := by
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, pow_two, ha]
  calc (a ^ n) ^ (2 : ℕ)
      = (a ^ n) ^ (2 : ℤ) := (zpow_natCast (a ^ n) 2).symm
    _ = a ^ (n * 2) := (zpow_mul a n 2).symm
    _ = a ^ (2 * n) := by rw [mul_comm]
    _ = (a ^ (2 : ℤ)) ^ n := zpow_mul a 2 n
    _ = 1 := by rw [h2, one_zpow]

end CFSG.OddStandard.SmallF3.HarrisU33.S4B

namespace CFSG.OddStandard.SmallF3.HarrisU33.S4A
open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem pt_elem_of_le {E D : Subgroup G} (hE : CFSG.Open.IsElemAbelian 2 E) (hDE : D ≤ E) :
    CFSG.Open.IsElemAbelian 2 D := by
  have : IsMulCommutative E := hE.1
  refine ⟨⟨⟨fun a b => ?_⟩⟩, fun x hx => hE.2 x (hDE hx)⟩
  have hab : (a : G) * b = b * a :=
    congrArg Subtype.val (mul_comm' (⟨(a : G), hDE a.2⟩ : E) ⟨(b : G), hDE b.2⟩)
  exact Subtype.ext hab

end CFSG.OddStandard.SmallF3.HarrisU33.S4A

namespace CFSG.SectionRank.QTK
open Subgroup
variable {A : Type*} {B : Type*} [Group A] [Group B]

public theorem _root_.CFSG.ASVolI.burnsideTA12_isElemAbelian_prod {p : ℕ} {E₁ : Subgroup A} {E₂ : Subgroup B}
    (h₁ : CFSG.Open.IsElemAbelian p E₁) (h₂ : CFSG.Open.IsElemAbelian p E₂) :
    CFSG.Open.IsElemAbelian p (E₁.prod E₂) := by
  refine ⟨⟨⟨fun a b => Subtype.ext ?_⟩⟩, fun x hx => ?_⟩
  · have ha := congrArg Subtype.val (h₁.1.is_comm.comm ⟨a.1.1, a.2.1⟩ ⟨b.1.1, b.2.1⟩)
    have hb := congrArg Subtype.val (h₂.1.is_comm.comm ⟨a.1.2, a.2.2⟩ ⟨b.1.2, b.2.2⟩)
    exact Prod.ext ha hb
  · exact Prod.ext (h₁.2 _ hx.1) (h₂.2 _ hx.2)

end CFSG.SectionRank.QTK

namespace CFSG.LocalAnalysis.EvenBN.Tits.N.P5.Strong
open Subgroup
open CFSG.Open
open scoped Pointwise commutatorElement
variable {G : Type*} [Group G]

public theorem _root_.CFSG.Sporadic.Co2Heavy.mul_self_of_isElemAbelian {A : Subgroup G} (hA : IsElemAbelian 2 A) {a : G} (ha : a ∈ A) :
    a * a = 1 := by
  rw [← pow_two]
  exact hA.2 a ha

end CFSG.LocalAnalysis.EvenBN.Tits.N.P5.Strong

namespace CFSG.ClassicalInvolution.Q3.PhilipHall.Frame.FrameAEmptyPf
open CFSG.Open
open scoped Matrix
set_option linter.unusedSectionVars false
variable {X : Type} [Group X]

public theorem elem_sq {E : Subgroup X} (hE : IsElemAbelian 2 E) {a : X} (ha : a ∈ E) :
    a * a = 1 := by
  simpa [sq] using hE.2 a ha

end CFSG.ClassicalInvolution.Q3.PhilipHall.Frame.FrameAEmptyPf

namespace CFSG.OddStandard.SmallF3.Omega

public theorem local_u_inv {G : Type} [Group G] {E : Subgroup G}
    (hE : CFSG.Open.IsElemAbelian 2 E) {a : G} (ha : a ∈ E) : a⁻¹ = a :=
  inv_eq_of_mul_eq_one_right (by rw [← sq]; exact hE.2 a ha)

end CFSG.OddStandard.SmallF3.Omega

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open Subgroup
open CFSG.Open
open scoped Pointwise
variable {G : Type*} [Group G]

public theorem s16c7_le_pCoreOf {N M : Subgroup G} (hNM : N ≤ M)
    (hn : ∀ m ∈ M, ∀ x ∈ N, m * x * m⁻¹ ∈ N) (hp : IsPGroup 2 N) : N ≤ pCoreOf 2 M := by
  have hle : N.subgroupOf M ≤ CFSG.pCore 2 ↥M := by
    apply le_sSup
    refine ⟨⟨fun l hl y => ?_⟩, hp.comap_subtype⟩
    rw [mem_subgroupOf] at hl ⊢
    simpa using hn (y : G) y.2 l hl
  calc N = (N.subgroupOf M).map M.subtype := (map_subgroupOf_eq_of_le hNM).symm
    _ ≤ pCoreOf 2 M := map_mono hle

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8.K328
open CFSG.Open

public theorem isElemAbelian_of_card_three {G : Type} [Group G] {Q : Subgroup G} (hQ : Nat.card Q = 3) :
    IsElemAbelian 3 Q := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : IsCyclic Q := isCyclic_of_prime_card hQ
  refine ⟨⟨⟨fun a b => (IsCyclic.commGroup : CommGroup Q).mul_comm a b⟩⟩, fun x hx => ?_⟩
  have h : (⟨x, hx⟩ : Q) ^ Nat.card Q = 1 := pow_card_eq_one'
  rw [hQ] at h
  simpa using congrArg Subtype.val h

end CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8.K328

namespace CFSG.Quasithin.F112R.St84
open scoped MatrixGroups
variable {F : Type*} [Field F]

public theorem _root_.CFSG.LargeExtraspecial.DW.exists_ne_zero_ne_one_of_four_le [Finite F] (hF : 4 ≤ Nat.card F) :
    ∃ a : F, a ≠ 0 ∧ a ≠ 1 := by
  classical
  by_contra h
  have h' : ∀ a : F, a = 0 ∨ a = 1 := by
    intro a
    by_cases h0 : a = 0
    · exact Or.inl h0
    · exact Or.inr (by
        by_contra h1
        exact h ⟨a, h0, h1⟩)
  have hinj : Function.Injective (fun x : F => if x = 0 then (0 : Fin 2) else 1) := by
    intro x y hxy
    rcases h' x with rfl | rfl <;> rcases h' y with rfl | rfl
    · rfl
    · simp at hxy
    · simp at hxy
    · rfl
  have hle := Nat.card_le_card_of_injective _ hinj
  simp at hle
  omega

end CFSG.Quasithin.F112R.St84

namespace CFSG.RankThree.PartTwo.Sec8.Hering611.J3T
open Subgroup
open CFSG
variable {G : Type*} [Group G]

public theorem _root_.CFSG.LocalAnalysis.GLTheoremA.H1431c.altS_isElemAbelian_closure {S : Set G} {p : ℕ} (hcomm : S.Pairwise Commute)
    (hp : ∀ a ∈ S, a ^ p = 1) : CFSG.Open.IsElemAbelian p (closure S) := by
  have := isMulCommutative_closure hcomm
  refine ⟨inferInstance, fun x hx => ?_⟩
  induction hx using Subgroup.closure_induction with
  | mem x hx => exact hp x hx
  | one => exact one_pow p
  | mul x y hx hy ihx ihy =>
    have hc : Commute x y := Subtype.ext_iff.1
      (IsMulCommutative.is_comm.comm (⟨x, hx⟩ : closure S) ⟨y, hy⟩)
    rw [hc.mul_pow, ihx, ihy, mul_one]
  | inv x hx ih => rw [inv_pow, ih, inv_one]

end CFSG.RankThree.PartTwo.Sec8.Hering611.J3T

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo.TwelveNineteen
open CFSG.Open
open Subgroup
variable {W : Type} [CommGroup W] [Finite W]

omit [Finite W] in
public theorem _root_.CFSG.LocalAnalysis.UniquenessCase.PartTwo.Inputs1719.SevenFour.h74_comm {p : ℕ} {A : Subgroup (MulAut W)} (hA : IsElemAbelian p A)
    {a b : MulAut W} (ha : a ∈ A) (hb : b ∈ A) : a * b = b * a := by
  exact congrArg Subtype.val (hA.1.is_comm.comm ⟨a, ha⟩ ⟨b, hb⟩)

end CFSG.LocalAnalysis.UniquenessCase.PartTwo.TwelveNineteen

namespace CFSG.LocalAnalysis.GLTheoremA.KD1426AltTenKlein

public theorem _root_.CFSG.LocalAnalysis.RankThreeUC.S15.L34Config.toAConfig_aux_elemAbelian {G : Type} [Group G] {p : ℕ} {F H : Subgroup G}
    (hH : CFSG.Open.IsElemAbelian p H) : CFSG.Open.IsElemAbelian p (H.subgroupOf F) := by
  refine ⟨⟨⟨fun x y => ?_⟩⟩, fun x hx => ?_⟩
  · apply Subtype.ext
    apply Subtype.ext
    have h := hH.1.is_comm.comm (⟨(x : G), Subgroup.mem_subgroupOf.1 x.2⟩ : ↥H)
      ⟨(y : G), Subgroup.mem_subgroupOf.1 y.2⟩
    simpa using congrArg Subtype.val h
  · apply Subtype.ext
    have := hH.2 (x : G) (Subgroup.mem_subgroupOf.1 hx)
    simpa using this

end CFSG.LocalAnalysis.GLTheoremA.KD1426AltTenKlein

namespace CFSG.SignalizerFunctor.Helpers
open CFSG.Open
universe groupUniverse
variable {GroupType : Type groupUniverse} [Group GroupType]

public theorem elementary_abelian_subgroupOf (prime : ℕ) (actor ambient : Subgroup GroupType)
    (elementary : IsElemAbelian prime actor) : IsElemAbelian prime (actor.subgroupOf ambient) := by
  let := elementary.1
  refine ⟨inferInstance, ?_⟩
  intro element member
  apply Subtype.ext
  exact elementary.2 element.val member

end CFSG.SignalizerFunctor.Helpers

namespace CFSG.OddStandard.Solomon75.AhatData

public theorem _root_.CFSG.LocalAnalysis.EvenBN.Tits.N.node10_isElemAbelian_of_sq {K : Type*} [Group K] {E : Subgroup K} (h : ∀ e ∈ E, e * e = 1) :
    CFSG.Open.IsElemAbelian 2 E := by
  refine ⟨⟨⟨fun a b => Subtype.ext ?_⟩⟩, fun x hx => by rw [pow_two]; exact h x hx⟩
  have hxy : (a : K) * b * ((a : K) * b) = 1 := h _ (E.mul_mem a.2 b.2)
  have ha := h a a.2
  have hb := h b b.2
  have hai : (a : K)⁻¹ = a := inv_eq_of_mul_eq_one_right ha
  have hbi : (b : K)⁻¹ = b := inv_eq_of_mul_eq_one_right hb
  have h' : (a : K) * b = ((a : K) * b)⁻¹ := (inv_eq_of_mul_eq_one_right hxy).symm
  rw [mul_inv_rev, hai, hbi] at h'
  exact h'

end CFSG.OddStandard.Solomon75.AhatData

namespace CFSG.LocalAnalysis.RankThreeTheoremC.TenThreeThree.ParabComm.GTwo
open scoped commutatorElement
variable {G : Type*} [Group G]

public theorem _root_.CFSG.ASVolI.burnsideI22P7_le_pCoreOf {A N : Subgroup G} (hNA : N ≤ A) (hN : ∀ a ∈ A, ∀ n ∈ N, a * n * a⁻¹ ∈ N)
    (h2 : IsPGroup 2 N) : N ≤ CFSG.Open.pCoreOf 2 A := by
  have hnorm : (N.subgroupOf A).Normal := ⟨fun n hn a => by
    rw [Subgroup.mem_subgroupOf] at hn ⊢
    simpa using hN a a.2 n hn⟩
  have hle : N.subgroupOf A ≤ CFSG.pCore 2 ↥A := le_sSup ⟨hnorm, h2.comap_subtype⟩
  intro n hn
  exact ⟨⟨n, hNA hn⟩, hle (by rwa [Subgroup.mem_subgroupOf]), rfl⟩

end CFSG.LocalAnalysis.RankThreeTheoremC.TenThreeThree.ParabComm.GTwo

namespace CFSG.LocalAnalysis.WeakClosure81.Asch1413
open CFSG.Open
open Subgroup

public theorem a1413SpEndLift_mem_four {G : Type*} [Group G] {A : Subgroup G} [Finite G]
    (hA : IsElemAbelian 2 A) (h4 : Nat.card A = 4) {a b x : G}
    (ha : a ∈ A) (hb : b ∈ A) (hx : x ∈ A) (ha1 : a ≠ 1) (hb1 : b ≠ 1) (hab : a ≠ b) :
    x = 1 ∨ x = a ∨ x = b ∨ x = a * b := by
  classical
  have hsq : ∀ y ∈ A, y * y = 1 := fun y hy => by rw [← pow_two]; exact hA.2 y hy
  have hab1 : a * b ≠ 1 := fun h => hab (by
    have := hsq a ha
    calc a = a * (a * b) := by rw [h, mul_one]
      _ = b := by rw [← mul_assoc, this, one_mul])
  have haba : a * b ≠ a := fun h => hb1 (by simpa using h)
  have habb : a * b ≠ b := fun h => ha1 (by simpa using h)
  by_contra hne
  simp only [not_or] at hne
  obtain ⟨hx1, hxa, hxb, hxab⟩ := hne
  have hsub : (({1, a, b, a * b, x} : Finset G) : Set G) ⊆ A := by
    intro y hy
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl
    · exact A.one_mem
    · exact ha
    · exact hb
    · exact A.mul_mem ha hb
    · exact hx
  have hcard : ({1, a, b, a * b, x} : Finset G).card = 5 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simpa using Ne.symm hxab
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨Ne.symm habb, Ne.symm hxb⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hab, Ne.symm haba, Ne.symm hxa⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨Ne.symm ha1, Ne.symm hb1, Ne.symm hab1, Ne.symm hx1⟩
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Set.ncard_coe_finset, hcard, ← Nat.card_coe_set_eq] at hle
  change 5 ≤ Nat.card A at hle
  omega

end CFSG.LocalAnalysis.WeakClosure81.Asch1413

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Open
open Subgroup

public theorem s16k_not_isCyclic_of_elemAbelian {A : Type} [Group A] [Finite A] {p : ℕ}
    (hp : p.Prime) {C : Subgroup A} (hC : IsElemAbelian p C) (hcard : p ^ 2 ≤ Nat.card C) :
    ¬ IsCyclic ↥C := by
  intro hcyc
  obtain ⟨g, hg⟩ := hcyc.exists_generator
  have hord : orderOf g = Nat.card C := orderOf_eq_card_of_forall_mem_zpowers hg
  have hgp : g ^ p = 1 := Subtype.ext (by simpa using hC.2 g g.2)
  have hle : orderOf g ≤ p := Nat.le_of_dvd hp.pos (orderOf_dvd_of_pow_eq_one hgp)
  rw [hord] at hle
  nlinarith [hp.two_le]

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.LocalAnalysis.RankFourTheoremC.PPointFrobenius
open Subgroup
open scoped MatrixGroups
variable {G : Type} [Group G] [Finite G] {p : ℕ} {x : G}

omit [Finite G] in
public theorem ms_isElemAbelian_mono {E F : Subgroup G} (hFE : F ≤ E)
    (hE : CFSG.Open.IsElemAbelian p E) : CFSG.Open.IsElemAbelian p F := by
  refine ⟨⟨⟨fun a b => Subtype.ext ?_⟩⟩, fun x hx => hE.2 x (hFE hx)⟩
  have h := hE.1.is_comm.comm (⟨(a : G), hFE a.2⟩ : E) ⟨(b : G), hFE b.2⟩
  have h2 := congrArg Subtype.val h
  exact h2

end CFSG.LocalAnalysis.RankFourTheoremC.PPointFrobenius

namespace CFSG.GH74.QTGen4.Recog.G23

end CFSG.GH74.QTGen4.Recog.G23

namespace CFSG.LocalAnalysis.RankThreeTheoremC.KFactProofs.Stroth.AlmostSimple
open CFSG.Open (IsElemAbelian)

public theorem exists_elemAbelian_sq_of_pRank_eq_two {P : Type*} [Group P] [Finite P] {p : ℕ}
    (hp : p.Prime) (h : CFSG.Open.pRank p (⊤ : Subgroup P) = 2) :
    ∃ E : Subgroup P, IsElemAbelian p E ∧ Nat.card E = p ^ 2 := by
  classical
  set S : Set ℕ := {k | ∃ E : Subgroup P, E ≤ ⊤ ∧ IsElemAbelian p E ∧ Nat.card E = p ^ k}
    with hS
  have hbot : IsElemAbelian p (⊥ : Subgroup P) := by
    refine ⟨⟨⟨fun a b => ?_⟩⟩, fun x hx => ?_⟩
    · have hab : a = b := Subsingleton.elim a b
      rw [hab]
    · rw [Subgroup.mem_bot.1 hx, one_pow]
  have hne : S.Nonempty := ⟨0, ⊥, le_top, hbot, by simp⟩
  have hbdd : BddAbove S := by
    refine ⟨Nat.card P, fun k hk => ?_⟩
    obtain ⟨E, -, -, hE⟩ := hk
    have h1 : p ^ k ≤ Nat.card P := hE ▸ Subgroup.card_le_card_group E
    exact (Nat.lt_pow_self hp.one_lt).le.trans h1
  have hmem := Nat.sSup_mem hne hbdd
  have hsup : sSup S = 2 := h
  rw [hsup] at hmem
  obtain ⟨E, -, hE, hc⟩ := hmem
  exact ⟨E, hE, hc⟩

end CFSG.LocalAnalysis.RankThreeTheoremC.KFactProofs.Stroth.AlmostSimple

namespace CFSG.OddStandard.AltStdSec.SwapPartner

public theorem _root_.CFSG.subnormal_of_chain {G : Type*} [Group G] {N M F : Subgroup G}
    (hNM : N ≤ M) (hMF : M ≤ F) (hN : ∀ m ∈ M, ∀ n ∈ N, m * n * m⁻¹ ∈ N)
    (hM : ∀ f ∈ F, ∀ m ∈ M, f * m * f⁻¹ ∈ M) : (N.subgroupOf F).IsSubnormal := by
  have hNMF : N.subgroupOf F ≤ M.subgroupOf F := by
    intro x hx
    rw [Subgroup.mem_subgroupOf] at hx ⊢
    exact hNM hx
  have hMnorm : (M.subgroupOf F).Normal := by
    rw [Subgroup.normal_subgroupOf_iff_le_normalizer hMF]
    exact Subgroup.le_normalizer_iff.mpr (fun f hf m hm => hM f hf m hm)
  have hNnorm : ((N.subgroupOf F).subgroupOf (M.subgroupOf F)).Normal := by
    rw [Subgroup.normal_subgroupOf_iff_le_normalizer hNMF, Subgroup.le_normalizer_iff]
    intro m hm n hn
    rw [Subgroup.mem_subgroupOf] at hn ⊢
    exact hN (m : G) (Subgroup.mem_subgroupOf.mp hm) (n : G) (Subgroup.mem_subgroupOf.mp hn)
  exact Subgroup.IsSubnormal.step _ _ hNMF hMnorm.isSubnormal hNnorm

end CFSG.OddStandard.AltStdSec.SwapPartner

namespace CFSG.StandardType.FrameRoute
open CFSG.Open

public theorem fsEnds_not_isCyclic_of_card {R : Type} [Group R] {E : Subgroup R} {k : ℕ}
    (hE : IsElemAbelian 3 E) (hcard : Nat.card E = 3 ^ k) (hk : 2 ≤ k) :
    ¬ IsCyclic E := by
  intro hcyc
  have : IsCyclic E := hcyc
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := E)
  have hg3 : g ^ 3 = 1 := Subtype.ext (by simpa using hE.2 (g : R) g.2)
  have hdvd : orderOf g ∣ 3 := orderOf_dvd_iff_pow_eq_one.mpr hg3
  have hle : Nat.card E ≤ 3 := by
    rw [← hg]
    exact Nat.le_of_dvd (by norm_num) hdvd
  have h9 : 9 ≤ Nat.card E := by
    rw [hcard]
    calc 9 = 3 ^ 2 := by norm_num
      _ ≤ 3 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  omega

end CFSG.StandardType.FrameRoute

namespace CFSG.Quasithin.Kleidman.F204
open CFSG.Open
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.LocalAnalysis.RankThreeTheoremC.Generic49U3.case1_isElemAbelian_bot : IsElemAbelian 2 (⊥ : Subgroup G) :=
  ⟨⟨⟨fun x y => by
      apply Subtype.ext
      have hx : (x : G) = 1 := Subgroup.mem_bot.mp x.2
      have hy : (y : G) = 1 := Subgroup.mem_bot.mp y.2
      simp [hx, hy]⟩⟩, fun x hx => by rw [Subgroup.mem_bot.mp hx]; simp⟩

end CFSG.Quasithin.Kleidman.F204

namespace CFSG.StandardType.LieKnownR2.F4
open CFSG.Open
open CFSG.StandardType

public theorem l10sf4a_conj_eq_of_mem {G : Type*} [Group G] {R : Subgroup G} {y : MulAut G}
    (hcent : pCoreOf 2 (Subgroup.normalizer (R : Set G)) ≤ Subgroup.centralizer (R : Set G))
    (hy : ∀ m ∈ Subgroup.normalizer (R : Set G),
      y m * m⁻¹ ∈ pCoreOf 2 (Subgroup.normalizer (R : Set G)))
    {m : G} (hm : m ∈ Subgroup.normalizer (R : Set G)) {x : G} (hx : x ∈ R) :
    y m * x * (y m)⁻¹ = m * x * m⁻¹ := by
  have hq : y m * m⁻¹ ∈ pCoreOf 2 (Subgroup.normalizer (R : Set G)) := hy m hm
  have hqc : y m * m⁻¹ ∈ Subgroup.centralizer (R : Set G) := hcent hq
  have hmx : m * x * m⁻¹ ∈ R := (Subgroup.mem_normalizer_iff.mp hm x).mp hx
  have hcomm : (m * x * m⁻¹) * (y m * m⁻¹) = (y m * m⁻¹) * (m * x * m⁻¹) :=
    Subgroup.mem_centralizer_iff.mp hqc (m * x * m⁻¹) hmx
  calc y m * x * (y m)⁻¹ = (y m * m⁻¹) * (m * x * m⁻¹) * (y m * m⁻¹)⁻¹ := by group
    _ = m * x * m⁻¹ := by rw [← hcomm]; group

end CFSG.StandardType.LieKnownR2.F4

namespace CFSG.StandardType

public theorem l02qj12_not_isCyclic {G : Type} [Group G] [Finite G] {p : ℕ} (hp : p.Prime)
    {D : Subgroup G} (hDel : CFSG.Open.IsElemAbelian p D) (hDcard : Nat.card D = p ^ 2) :
    ¬ IsCyclic ↥D := by
  rintro hcyc
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := D) (h := hcyc)
  have hgp : g ^ p = 1 := by
    apply Subtype.ext
    simpa using hDel.2 (g : G) g.2
  have hdvd : orderOf g ∣ p := orderOf_dvd_of_pow_eq_one hgp
  have hcard : orderOf g = p ^ 2 := by rw [hg, hDcard]
  have hpp : p ^ 2 ∣ p := hcard ▸ hdvd
  have hle : p ^ 2 ≤ p := Nat.le_of_dvd hp.pos hpp
  nlinarith [hp.two_le]

end CFSG.StandardType

namespace CFSG.LocalAnalysis.GLTheoremA.I141F
open CFSG.Open

end CFSG.LocalAnalysis.GLTheoremA.I141F

namespace CFSG.LocalAnalysis.GLTheoremA.S267Z.Uni
open CFSG.Open

public theorem _root_.CFSG.HardMathSupport.Solomon.LocalBalance.Lemma514Ns.isElemAbelian_inf_left' {G : Type*} [Group G] {p : ℕ} {E : Subgroup G}
    (hE : IsElemAbelian p E) (H : Subgroup G) : IsElemAbelian p (E ⊓ H) := by
  refine ⟨⟨⟨fun a b => ?_⟩⟩, fun x hx => hE.2 x hx.1⟩
  have hc := hE.1.is_comm.comm ⟨a, a.2.1⟩ ⟨b, b.2.1⟩
  have hc' : (a : G) * b = b * a := congrArg (Subtype.val : E → G) hc
  exact Subtype.ext hc'

end CFSG.LocalAnalysis.GLTheoremA.S267Z.Uni

namespace CFSG.RankThree.PartTwo.Sec3.Sims321
open CFSG
variable {G : Type*} [Group G] [Finite G]

end CFSG.RankThree.PartTwo.Sec3.Sims321

namespace CFSG.LocalAnalysis.GLTheoremA.KDRank3SmallL3
open CFSG.Open

public theorem isElemAbelian_three_range {A G : Type} [CommGroup A] [Group G] (f : A →* G)
    (hexp : ∀ a : A, a ^ 3 = 1) : IsElemAbelian 3 f.range := by
  refine ⟨⟨⟨fun x y => ?_⟩⟩, fun x hx => ?_⟩
  · rcases x with ⟨x, a, rfl⟩
    rcases y with ⟨y, b, rfl⟩
    apply Subtype.ext
    show f a * f b = f b * f a
    rw [← map_mul, ← map_mul, mul_comm]
  · obtain ⟨a, rfl⟩ := hx
    rw [← map_pow, hexp, map_one]

end CFSG.LocalAnalysis.GLTheoremA.KDRank3SmallL3

namespace CFSG.LocalAnalysis.GLTheoremA

public theorem d3f_commute {G : Type*} [Group G] {E : Subgroup G} (hE : CFSG.Open.IsElemAbelian 3 E) {a b : G}
    (ha : a ∈ E) (hb : b ∈ E) : a * b = b * a := by
  have h := hE.1.1.comm ⟨a, ha⟩ ⟨b, hb⟩
  simpa using congrArg Subtype.val h

end CFSG.LocalAnalysis.GLTheoremA

namespace CFSG.RankThree.PartTwo.Sec13.RonanStep131b.M12Inv
open scoped Pointwise commutatorElement

public theorem _root_.CFSG.HardMathSupport.Solomon.Coordinator.fi_elemAbelian_sup {G : Type*} [Group G] {E F : Subgroup G}
    (hE : CFSG.Open.IsElemAbelian 3 E) (hF : CFSG.Open.IsElemAbelian 3 F)
    (hcomm : ∀ e ∈ E, ∀ f ∈ F, e * f = f * e) : CFSG.Open.IsElemAbelian 3 (E ⊔ F) := by
  have hEc : ∀ x ∈ E, ∀ y ∈ E, x * y = y * x := fun x hx y hy =>
    congrArg Subtype.val (hE.1.is_comm.comm ⟨x, hx⟩ ⟨y, hy⟩)
  have hFc : ∀ x ∈ F, ∀ y ∈ F, x * y = y * x := fun x hx y hy =>
    congrArg Subtype.val (hF.1.is_comm.comm ⟨x, hx⟩ ⟨y, hy⟩)
  have hN : E ≤ Subgroup.normalizer (F : Set G) := fun e he =>
    Subgroup.centralizer_le_normalizer F (Subgroup.mem_centralizer_iff.mpr fun f hf =>
      (hcomm e he f hf).symm)
  have hset : ((E ⊔ F : Subgroup G) : Set G) = E * F :=
    Subgroup.coe_mul_of_left_le_normalizer_right E F hN
  have hmem : ∀ x ∈ E ⊔ F, ∃ e ∈ E, ∃ f ∈ F, x = e * f := fun x hx => by
    have : x ∈ ((E ⊔ F : Subgroup G) : Set G) := hx
    rw [hset] at this
    obtain ⟨e, he, f, hf, h⟩ := this
    exact ⟨e, he, f, hf, h.symm⟩
  refine ⟨⟨⟨fun x y => Subtype.ext ?_⟩⟩, fun x hx => ?_⟩
  · obtain ⟨e, he, f, hf, hx⟩ := hmem x x.2
    obtain ⟨e', he', f', hf', hy⟩ := hmem y y.2
    show (x : G) * y = y * x
    rw [hx, hy]
    have c1 : Commute e e' := hEc e he e' he'
    have c2 : Commute e f' := hcomm e he f' hf'
    have c3 : Commute f e' := (hcomm e' he' f hf).symm
    have c4 : Commute f f' := hFc f hf f' hf'
    exact (Commute.mul_left (c1.mul_right c2) (c3.mul_right c4)).eq
  · obtain ⟨e, he, f, hf, rfl⟩ := hmem x hx
    have c : Commute e f := hcomm e he f hf
    rw [c.mul_pow, hE.2 e he, hF.2 f hf, mul_one]

end CFSG.RankThree.PartTwo.Sec13.RonanStep131b.M12Inv

namespace CFSG.LocalAnalysis.RankThreeTheoremC.GL83P3A6Aux
open CFSG.Open
open Subgroup
open scoped Pointwise
variable {G : Type} [Group G]

public theorem _root_.CFSG.HardMathSupport.Solomon.LocalBalance.Lemma27Ns.j_isElemAbelian_zpowers {e : G} (he : e ^ 3 = 1) : IsElemAbelian 3 (zpowers e) := by
  refine ⟨IsMulCommutative.of_setLike_mul_comm fun a ha b hb => ?_, fun a ha => ?_⟩
  · obtain ⟨i, rfl⟩ := mem_zpowers_iff.mp ha
    obtain ⟨j, rfl⟩ := mem_zpowers_iff.mp hb
    exact ((Commute.refl e).zpow_zpow i j).eq
  · obtain ⟨i, rfl⟩ := mem_zpowers_iff.mp ha
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, he, one_zpow]

end CFSG.LocalAnalysis.RankThreeTheoremC.GL83P3A6Aux

namespace CFSG.LocalAnalysis.GLTheoremB.MovingAround.Lemma113d
open CFSG.Open
open scoped MatrixGroups Pointwise

public theorem _root_.CFSG.LocalAnalysis.GLTheoremA.i1426_elemAbelian_of_map_inj {H K : Type} [Group H] [Group K] {p : ℕ} (f : H →* K)
    (hf : Function.Injective f) {S : Subgroup H} (hS : IsElemAbelian p (S.map f)) :
    IsElemAbelian p S := by
  have hcomm : ∀ x ∈ S, ∀ y ∈ S, x * y = y * x := by
    intro x hx y hy
    apply hf
    rw [map_mul, map_mul]
    exact congrArg Subtype.val
      (hS.1.is_comm.comm ⟨f x, Subgroup.mem_map_of_mem f hx⟩ ⟨f y, Subgroup.mem_map_of_mem f hy⟩)
  refine ⟨⟨⟨fun x y => Subtype.ext (hcomm x.1 x.2 y.1 y.2)⟩⟩, fun x hx => ?_⟩
  apply hf
  rw [map_pow, map_one]
  exact hS.2 _ (Subgroup.mem_map_of_mem f hx)

end CFSG.LocalAnalysis.GLTheoremB.MovingAround.Lemma113d

namespace CFSG.LocalAnalysis.GLTheoremB.MovingAround.Lemma113d
open CFSG.Open
open scoped MatrixGroups Pointwise

public theorem isElemAbelian_top {H : Type} [Group H] {p : ℕ} {S : Subgroup H}
    (hS : IsElemAbelian p S) : IsElemAbelian p (⊤ : Subgroup ↥S) := by
  have hc : ∀ a b : ↥S, a * b = b * a := fun a b =>
    Subtype.ext (congrArg Subtype.val (hS.1.is_comm.comm ⟨a.1, a.2⟩ ⟨b.1, b.2⟩))
  refine ⟨⟨⟨fun x y => Subtype.ext (hc x.1 y.1)⟩⟩, fun x _ => Subtype.ext ?_⟩
  simpa using hS.2 _ x.2

end CFSG.LocalAnalysis.GLTheoremB.MovingAround.Lemma113d

namespace CFSG.HardMathSupport.Solomon.Coordinator.ChevQ.E6Three
open CFSG.Open

public theorem card_inf_eq_sq_of_decomp {X : Type*} [Group X] [Finite X] {p : ℕ} (hp : p.Prime)
    {E D : Subgroup X} (hE : IsElemAbelian p E) (hc : Nat.card E = p ^ 3) {φ : X} (hφE : φ ∈ E)
    (hφD : φ ∉ D) (hdec : ∀ x ∈ E, ∃ j : ℤ, x * (φ ^ j)⁻¹ ∈ D) :
    Nat.card (E ⊓ D : Subgroup X) = p ^ 2 := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  set B : Subgroup X := E ⊓ D with hB
  have hφ1 : φ ≠ 1 := fun h => hφD (h ▸ one_mem _)
  have hord : orderOf φ = p := orderOf_eq_prime (hE.2 _ hφE) hφ1
  let ψ : B × Subgroup.zpowers φ → E := fun bz =>
    ⟨(bz.1 : X) * bz.2, E.mul_mem bz.1.2.1 (Subgroup.zpowers_le.2 hφE bz.2.2)⟩
  have hsurj : Function.Surjective ψ := by
    rintro ⟨x₀, hx₀⟩
    obtain ⟨j, hj⟩ := hdec x₀ hx₀
    refine ⟨(⟨x₀ * (φ ^ j)⁻¹, E.mul_mem hx₀ (E.inv_mem (E.zpow_mem hφE j)), hj⟩,
      ⟨φ ^ j, Subgroup.zpow_mem_zpowers _ j⟩), ?_⟩
    apply Subtype.ext
    show x₀ * (φ ^ j)⁻¹ * φ ^ j = x₀
    group
  have h1 := Nat.card_le_card_of_surjective ψ hsurj
  rw [Nat.card_prod, Nat.card_zpowers, hord, hc] at h1
  have hBE : B ≤ E := inf_le_left
  obtain ⟨i, hi3, hBi⟩ := (Nat.dvd_prime_pow hp).1 (hc ▸ Subgroup.card_dvd_of_le hBE)
  have hBne : Nat.card B ≠ p ^ 3 := by
    intro h3
    have hBeq : B = E := Subgroup.eq_of_le_of_card_ge hBE (by rw [hc, h3])
    exact hφD (hBeq ▸ hφE : φ ∈ B).2
  rw [hBi] at h1 hBne ⊢
  have hp1 := hp.one_lt
  have h12 : p ^ 1 < p ^ 2 := Nat.pow_lt_pow_right hp1 (by norm_num)
  interval_cases i
  · rw [pow_zero] at h1
    nlinarith
  · rw [pow_one] at h1
    nlinarith
  · rfl
  · exact absurd rfl hBne

end CFSG.HardMathSupport.Solomon.Coordinator.ChevQ.E6Three

namespace CFSG.LocalAnalysis.GLTheoremA.H1017.Fi23Twist
open CFSG.Open
variable {G : Type} [Group G]

end CFSG.LocalAnalysis.GLTheoremA.H1017.Fi23Twist

namespace CFSG.LocalAnalysis.GLTheoremB.MovingAround.Claims126
open CFSG.Open
open scoped MatrixGroups commutatorElement

end CFSG.LocalAnalysis.GLTheoremB.MovingAround.Claims126

namespace CFSG.Quasithin.Fan86.Model
open CFSG.Open
variable {G : Type*} [Group G]

public theorem _root_.CFSG.Quasithin.card_pCoreOf_eq_card_pCore (L : Subgroup G) : Nat.card (pCoreOf 2 L) = Nat.card (Open.pCore 2 ↥L) :=
  Subgroup.card_map_of_injective L.subtype_injective

end CFSG.Quasithin.Fan86.Model

namespace CFSG.AGLEmbeddingD2.McLaughlin.WeakBlockModuleData
open CFSG.Open

public theorem _root_.CFSG.LocalAnalysis.GorensteinLyons.isElemAbelian_of_le_elem {G : Type*} [Group G] {p : ℕ} {E E' : Subgroup G} (h : E' ≤ E)
    (hE : IsElemAbelian p E) : IsElemAbelian p E' := by
  refine ⟨isMulCommutative_iff.mpr fun a b => ?_, fun x hx => hE.2 x (h hx)⟩
  have := isMulCommutative_iff.mp hE.1 ⟨a, h a.2⟩ ⟨b, h b.2⟩
  have h2 : ((a : G) * b : G) = (b : G) * a := congrArg Subtype.val this
  exact Subtype.ext h2

end CFSG.AGLEmbeddingD2.McLaughlin.WeakBlockModuleData

namespace CFSG.HardMathSupport.Solomon.Coordinator
open CFSG.Open
set_option linter.unusedSectionVars false

public theorem fi_elemAbelian_closure {G : Type*} [Group G] {S : Set G}
    (hc : ∀ a ∈ S, ∀ b ∈ S, a * b = b * a) (h3 : ∀ a ∈ S, a ^ 3 = 1) :
    IsElemAbelian 3 (Subgroup.closure S) := by
  have h1 : ∀ a ∈ Subgroup.closure S, ∀ s ∈ S, a * s = s * a := by
    intro a ha s hs
    have : Subgroup.closure S ≤ Subgroup.centralizer ({s} : Set G) := by
      rw [Subgroup.closure_le]
      intro x hx
      exact Subgroup.mem_centralizer_singleton_iff.2 (hc s hs x hx).symm
    exact Subgroup.mem_centralizer_singleton_iff.1 (this ha)
  have hab : ∀ a ∈ Subgroup.closure S, ∀ b ∈ Subgroup.closure S, a * b = b * a := by
    intro a ha b hb
    have : Subgroup.closure S ≤ Subgroup.centralizer ({a} : Set G) := by
      rw [Subgroup.closure_le]
      intro x hx
      exact Subgroup.mem_centralizer_singleton_iff.2 (h1 a ha x hx).symm
    exact (Subgroup.mem_centralizer_singleton_iff.1 (this hb)).symm
  refine ⟨⟨⟨fun a b => Subtype.ext (hab a a.2 b b.2)⟩⟩, fun x hx => ?_⟩
  induction hx using Subgroup.closure_induction with
  | mem y hy => exact h3 y hy
  | one => exact one_pow 3
  | mul a b ha hb iha ihb => rw [Commute.mul_pow (hab a ha b hb) 3, iha, ihb, one_mul]
  | inv a ha iha => rw [inv_pow, iha, inv_one]

end CFSG.HardMathSupport.Solomon.Coordinator

namespace CFSG.Quasithin.H13.A6.A6E9
open CFSG.Open

public theorem exists_nine_of_mulEquiv {X Y : Type} [Group X] [Group Y] (e : X ≃* Y)
    (h : ∃ E : Subgroup Y, IsElemAbelian 3 E ∧ Nat.card E = 9) :
    ∃ F : Subgroup X, IsElemAbelian 3 F ∧ Nat.card F = 9 := by
  obtain ⟨E, hE, hcard⟩ := h
  refine ⟨E.map e.symm.toMonoidHom, ⟨⟨⟨fun a b => Subtype.ext ?_⟩⟩, ?_⟩, ?_⟩
  · obtain ⟨a', ha', ha⟩ := Subgroup.mem_map.1 a.2
    obtain ⟨b', hb', hb⟩ := Subgroup.mem_map.1 b.2
    have := hE.1
    have h1 : a' * b' = b' * a' := setLike_mul_comm ha' hb'
    show (a : X) * b = b * a
    rw [← ha, ← hb, ← map_mul, ← map_mul, h1]
  · intro x hx
    obtain ⟨x', hx', rfl⟩ := Subgroup.mem_map.1 hx
    rw [← map_pow, hE.2 x' hx', map_one]
  · rw [Subgroup.card_map_of_injective e.symm.injective, hcard]

end CFSG.Quasithin.H13.A6.A6E9

namespace CFSG.HardMathSupport.Malle.Coordinator.CoverThreeNoInner
open scoped MatrixGroups
variable {G : Type*} [Group G]

public theorem _root_.CFSG.card_join_of_commuting_disjoint (H K : Subgroup G)
    (hcomm : ∀ h ∈ H, ∀ k ∈ K, Commute h k) (hdisj : Disjoint H K) :
    Nat.card ↥(H ⊔ K) = Nat.card H * Nat.card K := by
  let φ : H × K →* G := MonoidHom.noncommCoprod H.subtype K.subtype
    (fun h k => hcomm h.1 h.2 k.1 k.2)
  have hr : φ.range = H ⊔ K := by
    have := MonoidHom.noncommCoprod_range H.subtype K.subtype (fun h k => hcomm h.1 h.2 k.1 k.2)
    rw [Subgroup.range_subtype, Subgroup.range_subtype] at this
    exact this
  have hinj : Function.Injective φ := by
    refine (MonoidHom.noncommCoprod_injective H.subtype K.subtype
      (fun h k => hcomm h.1 h.2 k.1 k.2)).2 ⟨Subtype.val_injective, Subtype.val_injective, ?_⟩
    simpa only [Subgroup.range_subtype] using hdisj
  have h1 : Nat.card ↥(H ⊔ K) = Nat.card (H × K) := by
    rw [← hr]
    exact (Nat.card_congr (Equiv.ofInjective φ hinj)).symm
  rw [h1, Nat.card_prod]

end CFSG.HardMathSupport.Malle.Coordinator.CoverThreeNoInner

namespace CFSG.Quasithin.SimsF5
open CFSG.Open (IsElemAbelian)
variable {G : Type} [Group G]

public theorem atElem_comm {B : Subgroup G} (h : IsElemAbelian 2 B) :
    ∀ a ∈ B, ∀ b ∈ B, a * b = b * a :=
  fun a ha b hb => congrArg Subtype.val (isMulCommutative_iff.1 h.1 ⟨a, ha⟩ ⟨b, hb⟩)

end CFSG.Quasithin.SimsF5

namespace CFSG.LocalAnalysis.GLTheoremA.T173A
open CFSG.Open
open scoped commutatorElement MatrixGroups

public theorem isElemAbelian_top_fun (p d : ℕ) (F : Type) [Field F] :
    IsElemAbelian p (⊤ : Subgroup (Fin d → rootsOfUnity p F)) := by
  refine ⟨⟨⟨fun a b => Subtype.ext (funext fun i => mul_comm _ _)⟩⟩, ?_⟩
  · intro x hx
    funext i
    exact Subtype.ext (x i).2

end CFSG.LocalAnalysis.GLTheoremA.T173A

namespace CFSG.LocalAnalysis.UniquenessCase.UC22
open CFSG.Open
open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.Quasithin.E2.BorelLift.mem_pCore_of_coe {L : Subgroup G} {x : L}
    (hx : (x : G) ∈ CFSG.Open.pCoreOf 2 L) : x ∈ CFSG.pCore 2 L := by
  obtain ⟨y, hy, hyx⟩ := hx
  rw [Subtype.ext hyx] at hy
  exact hy

end CFSG.LocalAnalysis.UniquenessCase.UC22

namespace CFSG.HardMathSupport.Solomon.UniquenessMaximal
open CFSG.Open
variable {G : Type*} [Group G]

public theorem _root_.CFSG.HardMathSupport.Timmesfeld.ComponentBalance.mt113_comm_B {E : Subgroup G} (h : IsElemAbelian 3 E) :
    ∀ x ∈ E, ∀ y ∈ E, x * y = y * x := fun x hx y hy =>
  congrArg Subtype.val (isMulCommutative_iff.1 h.1 ⟨x, hx⟩ ⟨y, hy⟩)

end CFSG.HardMathSupport.Solomon.UniquenessMaximal

namespace CFSG.LocalAnalysis.GLTheoremA.H1017
open CFSG.Open

end CFSG.LocalAnalysis.GLTheoremA.H1017

namespace CFSG.LocalAnalysis.GLTheoremA.KU6Fix
open CFSG.Open

public theorem _root_.CFSG.HardMathSupport.Solomon.Coordinator.fi_elemAbelian_map {G H : Type*} [Group G] [Group H] {E : Subgroup G}
    (hE : IsElemAbelian 3 E) (f : G →* H) : IsElemAbelian 3 (E.map f) := by
  obtain ⟨hc', hp'⟩ := hE
  refine ⟨⟨⟨fun a b => Subtype.ext ?_⟩⟩, fun x hx => ?_⟩
  · obtain ⟨a', ha', hae⟩ := a.2
    obtain ⟨b', hb', hbe⟩ := b.2
    have h1 := congrArg Subtype.val (hc'.is_comm.comm (⟨a', ha'⟩ : E) ⟨b', hb'⟩)
    change (a : H) * b = b * a
    rw [← hae, ← hbe, ← map_mul, ← map_mul]
    exact congrArg f h1
  · obtain ⟨x', hx', rfl⟩ := hx
    rw [← map_pow, hp' x' hx', map_one]

end CFSG.LocalAnalysis.GLTheoremA.KU6Fix

namespace CFSG.LocalAnalysis.GLTheoremB.MovingAround.InputsMisc8

public theorem _root_.CFSG.HardMathSupport.Solomon.Coordinator.fi_elemAbelian_of_le {G : Type*} [Group G] {E F : Subgroup G}
    (hE : CFSG.Open.IsElemAbelian 3 E) (hFE : F ≤ E) : CFSG.Open.IsElemAbelian 3 F := by
  refine ⟨⟨⟨fun x y => Subtype.ext ?_⟩⟩, fun x hx => hE.2 x (hFE hx)⟩
  have := congrArg Subtype.val (hE.1.is_comm.comm (⟨x, hFE x.2⟩ : E) ⟨y, hFE y.2⟩)
  simpa using this

end CFSG.LocalAnalysis.GLTheoremB.MovingAround.InputsMisc8

namespace CFSG.OddStandard.Solomon75
open Subgroup
open CFSG
open scoped commutatorElement
variable {X : Type} [Group X] [Finite X]

omit [Finite X] in
public theorem l66_isElemAbelian_pair {a b : X} (ha : a ^ 2 = 1) (hb : b ^ 2 = 1)
    (hab : a * b = b * a) : CFSG.Open.IsElemAbelian 2 (Subgroup.closure ({a, b} : Set X)) := by
  have hcomm : IsMulCommutative (Subgroup.closure ({a, b} : Set X)) :=
    Subgroup.isMulCommutative_closure (by
      intro x hx y hy _
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · exact Commute.refl _
      · rw [Set.mem_singleton_iff.mp hy]; exact hab
      · rw [Set.mem_singleton_iff.mp hx]; exact hab.symm
      · rw [Set.mem_singleton_iff.mp hx, Set.mem_singleton_iff.mp hy])
  refine ⟨hcomm, fun x hx => ?_⟩
  induction hx using Subgroup.closure_induction with
  | mem y hy =>
    rcases hy with rfl | hy
    · exact ha
    · rw [Set.mem_singleton_iff.mp hy]; exact hb
  | one => simp
  | mul y z hy' hz' hy hz =>
    have hc : y * z = z * y := by
      have h := hcomm.is_comm.comm (⟨y, hy'⟩ : Subgroup.closure ({a, b} : Set X)) ⟨z, hz'⟩
      exact congrArg Subtype.val h
    rw [(show Commute y z from hc).mul_pow, hy, hz, one_mul]
  | inv y hy' hy => rw [inv_pow, hy, inv_one]

end CFSG.OddStandard.Solomon75

namespace CFSG.LocalAnalysis.GLTheoremA.KD264Lie.X1F4
open CFSG.Open

public theorem _root_.CFSG.LocalAnalysis.UniquenessCase.PartTwo.s16g_isElemAbelian_comap {G H : Type*} [Group G] [Group H] {p : ℕ} {f : G →* H}
    (hf : Function.Injective f) {U : Subgroup H} (hU : IsElemAbelian p U) :
    IsElemAbelian p (U.comap f) := by
  refine ⟨⟨⟨fun a b => ?_⟩⟩, fun x hx => ?_⟩
  · apply Subtype.ext
    apply hf
    have h := congrArg Subtype.val (hU.1.is_comm.comm ⟨f a, a.2⟩ ⟨f b, b.2⟩)
    simpa [map_mul] using h
  · apply hf
    rw [map_pow, map_one]
    exact hU.2 _ hx

end CFSG.LocalAnalysis.GLTheoremA.KD264Lie.X1F4

namespace CFSG.LocalAnalysis.GLTheoremB.MovingAround.AltFacts4
open CFSG.Open

end CFSG.LocalAnalysis.GLTheoremB.MovingAround.AltFacts4

namespace CFSG.RankThree.GF2n.Tim77
open CFSG
open CFSG.Open
open Subgroup
open scoped Pointwise
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem notation_isPGroup_two_of_le {E H : Subgroup G} (hE : IsElemAbelian 2 E) (hH : H ≤ E) :
    IsPGroup 2 H := by
  rintro ⟨w, hw⟩
  refine ⟨1, Subtype.ext ?_⟩
  simpa using hE.2 w (hH hw)

end CFSG.RankThree.GF2n.Tim77

namespace CFSG.HardMathSupport.GuralnickMalle
open CFSG.Open

public theorem _root_.CFSG.LocalAnalysis.RankThreeUC.AGL81C.isElemAbelian_range_gen {G H : Type*} [Group G] [Group H] {p : ℕ} {E : Subgroup G}
    (hE : IsElemAbelian p E) (f : E →* H) : IsElemAbelian p f.range := by
  refine ⟨?_, ?_⟩
  · rw [isMulCommutative_iff]
    intro x y
    obtain ⟨a, ha⟩ := MonoidHom.mem_range.mp x.2
    obtain ⟨b, hb⟩ := MonoidHom.mem_range.mp y.2
    apply Subtype.ext
    show (x : H) * y = y * x
    rw [← ha, ← hb, ← map_mul, ← map_mul, isMulCommutative_iff.mp hE.1 a b]
  · intro x hx
    obtain ⟨a, rfl⟩ := MonoidHom.mem_range.mp hx
    show (f a) ^ p = 1
    rw [← map_pow, show a ^ p = 1 from Subtype.ext (by simpa using hE.2 a.1 a.2), map_one]

end CFSG.HardMathSupport.GuralnickMalle

namespace CFSG.Quasithin.H13.Ch4.E443
open CFSG.Open
open scoped Pointwise commutatorElement
variable {H : Type} [Group H] [Finite H]

omit [Finite H] in
public theorem pCoreOf_eq_bot_of_pCore {K : Subgroup H} (hK : CFSG.pCore 2 ↥K = ⊥) : pCoreOf 2 K = ⊥ := by
  unfold pCoreOf
  rw [hK, Subgroup.map_bot]

end CFSG.Quasithin.H13.Ch4.E443

namespace CFSG.Quasithin.EmptyFaithfulMultiple
open CFSG.Open
variable {G : Type*} [Group G]

public theorem isElemAbelian_of_card_eq_three {C : Subgroup G} (hC : Nat.card C = 3) :
    IsElemAbelian 3 C := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : IsCyclic C := isCyclic_of_prime_card hC
  refine ⟨inferInstance, fun x hx => ?_⟩
  have h := pow_card_eq_one' (G := C) (x := ⟨x, hx⟩)
  rw [hC] at h
  exact congrArg Subtype.val h

end CFSG.Quasithin.EmptyFaithfulMultiple

namespace CFSG.Quasithin.S151TB
open CFSG.Open
open scoped commutatorElement Pointwise
variable {G : Type} [Group G] [Finite G] {K : Subgroup G}

omit [Finite G] in
public theorem mem_pCoreOf_iff_of_ker_eq {Q : Type*} [Group Q] {α : ↥K →* Q}
    (hk : α.ker = CFSG.pCore 2 ↥K) {x : G} (hx : x ∈ K) :
    x ∈ pCoreOf 2 K ↔ α ⟨x, hx⟩ = 1 := by
  rw [← MonoidHom.mem_ker, hk]
  constructor
  · rintro ⟨y, hy, hyx⟩
    have : y = ⟨x, hx⟩ := Subtype.ext hyx
    rwa [this] at hy
  · intro h
    exact ⟨⟨x, hx⟩, h, rfl⟩

end CFSG.Quasithin.S151TB

namespace CFSG.HardMathSupport.Timmesfeld.Tables.Census

public theorem pRank_three_le_one_of_sylow_cyclic {X : Type} [Group X] [Finite X]
    (h : ∀ R : Sylow 3 X, IsCyclic R) : CFSG.Open.pRank 3 (⊤ : Subgroup X) ≤ 1 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  refine csSup_le' ?_
  rintro r ⟨E, -, hE, hcard⟩
  have hP : IsPGroup 3 E := fun x => ⟨1, by
    rw [pow_one]
    exact Subtype.ext (hE.2 x x.2)⟩
  obtain ⟨R, hER⟩ := hP.exists_le_sylow
  have : IsCyclic E := by
    have := h R
    exact Subgroup.isCyclic_of_le hER
  have hexp : Monoid.exponent E = Nat.card E := IsCyclic.exponent_eq_card
  have hdvd : Monoid.exponent E ∣ 3 := by
    refine Monoid.exponent_dvd_of_forall_pow_eq_one fun x => ?_
    exact Subtype.ext (hE.2 x x.2)
  have : 3 ^ r ∣ 3 ^ 1 := by
    rw [← hcard, ← hexp, pow_one]
    exact hdvd
  exact (Nat.pow_dvd_pow_iff_le_right (by norm_num)).1 this

end CFSG.HardMathSupport.Timmesfeld.Tables.Census

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo.Inputs1719.SevenFour
open CFSG.Open
open Subgroup
variable {W : Type} [CommGroup W] [Finite W]

end CFSG.LocalAnalysis.UniquenessCase.PartTwo.Inputs1719.SevenFour

namespace CFSG.LocalAnalysis.GLTheoremB.Prop95Iv
open CFSG.Open
open scoped commutatorElement
variable {X : Type} [Group X] [Finite X]

end CFSG.LocalAnalysis.GLTheoremB.Prop95Iv

namespace CFSG.Quasithin.H13.U3.GC137
open Subgroup
open CFSG.Open
open scoped IsMulCommutative commutatorElement
variable {G : Type} [Group G]

public theorem mem_pCoreOf_iff_gc (L : Subgroup G) (x : ↥L) :
    (x : G) ∈ pCoreOf 2 L ↔ x ∈ CFSG.pCore 2 ↥L := by
  constructor
  · rintro ⟨y, hy, hyx⟩
    have : y = x := Subtype.ext hyx
    rwa [← this]
  · intro hx
    exact ⟨x, hx, rfl⟩

end CFSG.Quasithin.H13.U3.GC137

namespace CFSG.GH74.QTGen4.DSGen4.L34Loc
open CFSG.Open
variable {X : Type*} [Group X]

public theorem _root_.CFSG.OddStandard.SmallF3.HarrisU33.L34Z.card_modEq_one_of_fixedPointFree_aux [Finite X] {E : Subgroup X} (_hE : IsElemAbelian 2 E)
    {x : X} (hx3 : x ^ 3 = 1) (hxE : ∀ e ∈ E, x * e * x⁻¹ ∈ E)
    (hff : ∀ e ∈ E, x * e * x⁻¹ = e → e = 1) : Nat.card E ≡ 1 [MOD 3] := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let f : ↥E → ↥E := fun e => ⟨x * e * x⁻¹, hxE e e.2⟩
  have hfinj : Function.Injective f := by
    intro e e' h
    have h' : x * (e : X) * x⁻¹ = x * (e' : X) * x⁻¹ := congrArg Subtype.val h
    exact Subtype.ext (mul_left_cancel (mul_right_cancel h'))
  let σ : Equiv.Perm ↥E := Equiv.ofBijective f ⟨hfinj, Finite.surjective_of_injective hfinj⟩
  have hσf : ∀ e : ↥E, σ e = f e := fun e => rfl
  have hσ3 : σ ^ 3 = 1 := by
    ext e
    have hcalc : x * (x * (x * (e : X) * x⁻¹) * x⁻¹) * x⁻¹ = (e : X) := by
      have k1 : x * (x * (x * (e : X) * x⁻¹) * x⁻¹) * x⁻¹ = x ^ 3 * (e : X) * (x ^ 3)⁻¹ := by
        simp only [pow_succ, pow_zero, one_mul, mul_assoc, mul_inv_rev]
      rw [k1, hx3, inv_one, mul_one, one_mul]
    simp only [pow_succ, pow_zero, one_mul, Equiv.Perm.mul_apply, Equiv.Perm.one_apply, hσf]
    exact hcalc
  have hord : orderOf σ ∣ 3 ^ 1 := by
    rw [pow_one]
    exact orderOf_dvd_of_pow_eq_one hσ3
  have hpG : IsPGroup 3 (Subgroup.zpowers σ) := by
    rw [IsPGroup.iff_card]
    obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow Nat.prime_three).1 hord
    exact ⟨i, by rw [Nat.card_zpowers, hi]⟩
  have hfix : MulAction.fixedPoints (Subgroup.zpowers σ) ↥E = {1} := by
    ext e
    rw [Set.mem_singleton_iff, MulAction.mem_fixedPoints]
    constructor
    · intro h
      have hσe : σ e = e := by
        have := h ⟨σ, Subgroup.mem_zpowers σ⟩
        simpa using this
      have h2 : f e = e := by rw [← hσf]; exact hσe
      have hfe : x * (e : X) * x⁻¹ = e := congrArg Subtype.val h2
      exact Subtype.ext (hff e e.2 hfe)
    · rintro rfl m
      have hst : Subgroup.zpowers σ ≤ MulAction.stabilizer (Equiv.Perm ↥E) (1 : ↥E) := by
        rw [Subgroup.zpowers_le, MulAction.mem_stabilizer_iff, Equiv.Perm.smul_def, hσf]
        exact Subtype.ext (by simp [f])
      have hm := hst m.2
      rw [MulAction.mem_stabilizer_iff] at hm
      exact hm
  have hcard := hpG.card_modEq_card_fixedPoints ↥E
  rw [hfix] at hcard
  simpa using hcard

end CFSG.GH74.QTGen4.DSGen4.L34Loc

namespace CFSG.Quasithin.SBc16
open CFSG.Open
variable {G : Type} [Group G]

public theorem _root_.CFSG.ASVolI.burnsideJ7_mem_pCore_iff (K : Subgroup G) (x : ↥K) :
    x ∈ CFSG.Open.pCore 2 ↥K ↔ (x : G) ∈ pCoreOf 2 K :=
  (Subgroup.mem_map_iff_mem K.subtype_injective).symm

end CFSG.Quasithin.SBc16

namespace CFSG.OddStandard.HigherRank.YamadaG23
open Subgroup
open CFSG.Open
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.ASVolI.burnsideF4gG2TwoInv_pCoreOf_eq_self {K : Subgroup G} (hK : IsPGroup 2 ↥K) :
    pCoreOf 2 K = K := by
  show (pCore 2 ↥K).map K.subtype = K
  apply le_antisymm (Subgroup.map_subtype_le _)
  intro b hb
  have htop : (⊤ : Subgroup ↥K) ≤ pCore 2 ↥K :=
    le_sSup ⟨Subgroup.normal_top, hK.of_equiv Subgroup.topEquiv.symm⟩
  exact ⟨⟨b, hb⟩, htop (Subgroup.mem_top _), rfl⟩

end CFSG.OddStandard.HigherRank.YamadaG23

namespace CFSG.RankThree.PartTwo.Sec4.Ronan148C

public theorem isElemAbelian_three_of_le {G : Type*} [Group G] {E F : Subgroup G}
    (hF : CFSG.Open.IsElemAbelian 3 F) (h : E ≤ F) : CFSG.Open.IsElemAbelian 3 E := by
  refine ⟨⟨⟨fun a b => ?_⟩⟩, fun x hx => hF.2 x (h hx)⟩
  apply Subtype.ext
  have h1 := hF.1.is_comm.comm ⟨a, h a.2⟩ ⟨b, h b.2⟩
  have h2 := congrArg Subtype.val h1
  simpa using h2

end CFSG.RankThree.PartTwo.Sec4.Ronan148C

namespace CFSG.LocalAnalysis.GLTheoremA.KD264Lie.X1LinCore
open CFSG.Open

public theorem _root_.CFSG.HardMathSupport.Timmesfeld.Tables.T1b.exists_card_pow_of_isElemAbelian {G : Type*} [Group G] [Finite G] {E : Subgroup G}
    (hE : IsElemAbelian 3 E) :
    ∃ k : ℕ, Nat.card E = 3 ^ k := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have hP : IsPGroup 3 E := by
    intro g
    refine ⟨1, ?_⟩
    apply Subtype.ext
    rw [pow_one]
    exact hE.2 g.1 g.2
  exact hP.exists_card_eq

end CFSG.LocalAnalysis.GLTheoremA.KD264Lie.X1LinCore

namespace CFSG.LocalAnalysis.RankFourTheoremC.PEmpty.KF2025.G2
open Subgroup
open CFSG.Open
variable {G : Type} {H : Type} [Group G] [Group H]

public theorem _root_.CFSG.Quasithin.H13.K1262Two.isElemAbelian_map_mulEquiv' (e : G ≃* H) {E : Subgroup G} (hE : IsElemAbelian 2 E) :
    IsElemAbelian 2 (E.map e.toMonoidHom) := by
  refine ⟨⟨⟨fun a b => ?_⟩⟩, ?_⟩
  · rcases a with ⟨_, x, hx, rfl⟩
    rcases b with ⟨_, y, hy, rfl⟩
    apply Subtype.ext
    show e x * e y = e y * e x
    rw [← map_mul, ← map_mul]
    congr 1
    exact congrArg Subtype.val (hE.1.is_comm.comm ⟨x, hx⟩ ⟨y, hy⟩)
  · rintro _ ⟨x, hx, rfl⟩
    show e x ^ 2 = 1
    rw [← map_pow, hE.2 x hx, map_one]

end CFSG.LocalAnalysis.RankFourTheoremC.PEmpty.KF2025.G2

namespace CFSG.GH74.QTGen4.DSGen4.DSBJZ2
open CFSG.Open
open scoped commutatorElement
variable {G : Type} [Group G]

end CFSG.GH74.QTGen4.DSGen4.DSBJZ2

namespace CFSG.LinearGroups

end CFSG.LinearGroups

namespace CFSG.Quasithin.SimsF5
open CFSG.Open (IsElemAbelian)
variable {G : Type} [Group G]

public theorem atIsElem {B : Subgroup G} (hab : ∀ a ∈ B, ∀ b ∈ B, a * b = b * a)
    (hsq : ∀ a ∈ B, a * a = 1) : IsElemAbelian 2 B :=
  ⟨isMulCommutative_iff.2 fun a b => Subtype.ext (hab a a.2 b b.2), fun x hx => by
    rw [pow_two]
    exact hsq x hx⟩

end CFSG.Quasithin.SimsF5

namespace CFSG.LocalAnalysis.RankFourTheoremC
open CFSG.Open
open Subgroup
variable {G : Type*} [Group G] [Finite G]

omit [Finite G] in
public theorem card_zpowers_of_isElemAbelian {p : ℕ} (hp : p.Prime) {D : Subgroup G}
    (hD : IsElemAbelian p D) {y : G} (hyD : y ∈ D) (hy1 : y ≠ 1) : Nat.card (zpowers y) = p := by
  have : Fact p.Prime := ⟨hp⟩
  rw [Nat.card_zpowers, orderOf_eq_prime (hD.2 y hyD) hy1]

end CFSG.LocalAnalysis.RankFourTheoremC

namespace CFSG.RankThreeEvenClassification.Helpers
universe u
open CFSG.Open
open CFSG.Open

public theorem charTwoType_local_centralizer {G : Type u} [Group G] (hchar : IsCharTwoType G)
    (subgroup : Subgroup G) (hlocal : IsTwoLocal subgroup) :
    Subgroup.centralizer (pCore 2 subgroup : Set subgroup) ≤ pCore 2 subgroup := by
  intro element hcentral
  have hambient : (element : G) ∈ Subgroup.centralizer (pCoreOf 2 subgroup : Set G) := by
    apply Subgroup.mem_centralizer_iff.mpr
    intro other hother
    obtain ⟨preimage, hpreimage, rfl⟩ := Subgroup.mem_map.mp hother
    have heq := Subgroup.mem_centralizer_iff.mp hcentral preimage hpreimage
    exact congrArg Subtype.val heq
  have hcore := hchar subgroup hlocal ⟨element.property, hambient⟩
  exact (Subgroup.mem_map_iff_mem subgroup.subtype_injective).mp hcore

end CFSG.RankThreeEvenClassification.Helpers

namespace CFSG.LocalAnalysis.RankFourTheoremC.PEmpty.L630
open CFSG.Open
open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.LocalAnalysis.WeakClosure81.le_pCoreOf_of_isPGroup_of_normal {p : ℕ} {H N : Subgroup G} (hNH : N ≤ H) (hN : (N.subgroupOf H).Normal)
    (hpN : IsPGroup p N) : N ≤ pCoreOf p H := by
  have hsub : IsPGroup p (N.subgroupOf H) := hpN.comap_subtype
  have h1 : N.subgroupOf H ≤ CFSG.pCore p ↥H := le_sSup ⟨hN, hsub⟩
  have h2 : N = (N.subgroupOf H).map H.subtype := (Subgroup.map_subgroupOf_eq_of_le hNH).symm
  unfold pCoreOf
  calc N = (N.subgroupOf H).map H.subtype := h2
    _ ≤ _ := Subgroup.map_mono h1

end CFSG.LocalAnalysis.RankFourTheoremC.PEmpty.L630

namespace CFSG.LocalAnalysis.RankThreeTheoremC.GL83P3L34Aux.Data
open CFSG.Open
open Subgroup
open scoped Pointwise
variable {Y : Type} [Group Y] [Finite Y]

end CFSG.LocalAnalysis.RankThreeTheoremC.GL83P3L34Aux.Data

namespace CFSG.LocalAnalysis.RankThreeTheoremC
open CFSG.Open
open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem rk2_le_centralizer_of_mem {E : Subgroup G} (hE : IsElemAbelian 3 E) {u : G}
    (hu : u ∈ E) : E ≤ centralizer ({u} : Set G) := fun e he =>
  mem_centralizer_singleton_iff.2
    (congrArg Subtype.val (hE.1.is_comm.comm ⟨e, he⟩ ⟨u, hu⟩))

end CFSG.LocalAnalysis.RankThreeTheoremC

namespace CFSG.LocalAnalysis.GLTheoremA.S9.Cl
open CFSG.Open
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.LocalAnalysis.GLTheoremB.Prop95Iv.g7_orderOf_eq_three {D : Subgroup G} (hD : IsElemAbelian 3 D) {a : G} (haD : a ∈ D)
    (ha1 : a ≠ 1) : orderOf a = 3 := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact orderOf_eq_prime (hD.2 a haD) ha1

end CFSG.LocalAnalysis.GLTheoremA.S9.Cl

namespace CFSG.Quasithin.H13.Ch9.KGFF

public theorem _root_.CFSG.LocalAnalysis.UniquenessCase.PartTwo.Small.s1667_kg_card_le_two_of_le_cyclic {K : Type} [Group K] [Finite K] {Z E₀ : Subgroup K}
    (hZ : IsCyclic ↥Z) (hE₀ : E₀ ≤ Z) (hE : CFSG.Open.IsElemAbelian 2 E₀) : Nat.card E₀ ≤ 2 := by
  have hc : IsCyclic ↥(E₀.subgroupOf Z) := Subgroup.isCyclic _
  have hc' : IsCyclic ↥E₀ := isCyclic_of_surjective
    (Subgroup.subgroupOfEquivOfLe hE₀).toMonoidHom (Subgroup.subgroupOfEquivOfLe hE₀).surjective
  obtain ⟨g, hg⟩ := hc'.exists_generator
  rw [← orderOf_eq_card_of_forall_mem_zpowers hg]
  exact Nat.le_of_dvd (by norm_num)
    (orderOf_dvd_of_pow_eq_one (Subtype.ext (by simpa using hE.2 g g.2)))

end CFSG.Quasithin.H13.Ch9.KGFF

namespace CFSG.Quasithin.RonanG73
open CFSG.Open

public theorem _root_.CFSG.CGT.T75I.isElemAbelian_comap_subtype {M : Type*} [Group M] {A : Subgroup M} (hA : IsElemAbelian 2 A)
    (K : Subgroup M) : IsElemAbelian 2 (A.subgroupOf K) := by
  obtain ⟨hcomm, hpow⟩ := hA
  refine ⟨⟨⟨fun a b => ?_⟩⟩, fun x hx => ?_⟩
  · apply Subtype.ext
    apply Subtype.ext
    have := hcomm.is_comm.comm ⟨(a : ↥K).1, a.2⟩ ⟨(b : ↥K).1, b.2⟩
    exact congrArg (fun z : ↥A => (z : M)) this
  · apply Subtype.ext
    have := hpow (x : M) hx
    simpa using this

end CFSG.Quasithin.RonanG73

namespace CFSG.HardMathSupport.Timmesfeld.FieldBonus
open CFSG.Open

public theorem isElemAbelian_range_of_comm_pow {p : ℕ} {A G : Type*} [Group A] [Group G]
    (hcomm : ∀ a b : A, a * b = b * a) (hpow : ∀ a : A, a ^ p = 1) (g : A →* G) :
    IsElemAbelian p g.range := by
  refine ⟨⟨⟨fun a b => ?_⟩⟩, fun y hy => ?_⟩
  · obtain ⟨x, hx⟩ := MonoidHom.mem_range.1 a.2
    obtain ⟨z, hz⟩ := MonoidHom.mem_range.1 b.2
    apply Subtype.ext
    change (a : G) * b = b * a
    rw [← hx, ← hz, ← map_mul, ← map_mul, hcomm]
  · obtain ⟨x, rfl⟩ := MonoidHom.mem_range.1 hy
    rw [← map_pow, hpow, map_one]

end CFSG.HardMathSupport.Timmesfeld.FieldBonus

namespace CFSG.LocalAnalysis.SteinbergBK

public theorem _root_.CFSG.isPGroup_two_of_forall_odd {G : Type*} [Group G] [Finite G] {K : Subgroup G}
    (h : ∀ σ ∈ K, Odd (orderOf σ) → σ = 1) : IsPGroup 2 K := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [IsPGroup.iff_orderOf]
  intro σ
  obtain ⟨j, m, hm, hσ⟩ := Nat.exists_eq_two_pow_mul_odd (orderOf_pos σ).ne'
  refine ⟨j, ?_⟩
  have h1 : orderOf (σ ^ 2 ^ j) = m := by
    have hg : Nat.gcd (2 ^ j * m) (2 ^ j) = 2 ^ j := Nat.gcd_eq_right (dvd_mul_right _ _)
    rw [orderOf_pow' σ (by positivity), hσ, hg, Nat.mul_div_cancel_left _ (by positivity)]
  have h2 : σ ^ 2 ^ j = 1 := by
    have h3 := h ((σ : G) ^ 2 ^ j) (K.pow_mem σ.2 _) (by
      rw [← Subgroup.coe_pow, Subgroup.orderOf_coe, h1]
      exact hm)
    exact Subtype.ext (by simpa using h3)
  have h4 : orderOf (σ ^ 2 ^ j) = 1 := by rw [h2, orderOf_one]
  rw [h1] at h4
  rw [hσ, h4, mul_one]

end CFSG.LocalAnalysis.SteinbergBK

namespace CFSG.QuasithinUnique.BenderBranch
open CFSG.Open
variable {G : Type*} [Group G] (U : Subgroup G)

public theorem sq_eq_one_of_fact [hU : Fact (IsElemAbelian 2 U)] (x : U) : x ^ 2 = 1 :=
  Subtype.ext (by simpa using hU.out.2 x x.2)

end CFSG.QuasithinUnique.BenderBranch

namespace CFSG.LocalAnalysis.UniquenessCase.UC6
open Subgroup
open CFSG.Open

public theorem _root_.CFSG.LocalAnalysis.UniquenessCase.PartTwo.s16h_isElemAbelian_of_card_eq_prime {G : Type*} [Group G] {p : ℕ} (hp : p.Prime)
    {Z : Subgroup G} (hZ : Nat.card Z = p) : IsElemAbelian p Z := by
  have : Fact p.Prime := ⟨hp⟩
  have : IsCyclic Z := isCyclic_of_prime_card hZ
  refine ⟨inferInstance, fun x hx => ?_⟩
  have h1 : (⟨x, hx⟩ : Z) ^ Nat.card Z = 1 := by
    have : Finite Z := Nat.finite_of_card_ne_zero (by rw [hZ]; exact hp.ne_zero)
    exact pow_card_eq_one'
  rw [hZ] at h1
  simpa using congrArg Subtype.val h1

end CFSG.LocalAnalysis.UniquenessCase.UC6

namespace CFSG.Quasithin.SimsF5
open CFSG.Open (IsElemAbelian)
variable {G : Type} [Group G]

end CFSG.Quasithin.SimsF5

namespace CFSG.HardMathSupport.C14Cl
open CFSG
open CFSG.Open

public theorem cM8_isElemAbelian_map {G G' : Type*} [Group G] [Group G'] {p : ℕ}
    {E : Subgroup G} (hE : IsElemAbelian p E) (f : G →* G') (_hf : Function.Injective f) :
    IsElemAbelian p (E.map f) := by
  have := hE.1
  refine ⟨⟨⟨fun a b => ?_⟩⟩, fun y hy => ?_⟩
  · obtain ⟨x, hx, hax⟩ := Subgroup.mem_map.1 a.2
    obtain ⟨z, hz, hbz⟩ := Subgroup.mem_map.1 b.2
    apply Subtype.ext
    change (a : G') * b = b * a
    rw [← hax, ← hbz, ← map_mul, ← map_mul]
    exact congrArg (fun w : E => f w) (mul_comm' (⟨x, hx⟩ : E) ⟨z, hz⟩)
  · obtain ⟨x, hx, rfl⟩ := Subgroup.mem_map.1 hy
    rw [← map_pow, hE.2 x hx, map_one]

end CFSG.HardMathSupport.C14Cl

namespace CFSG.LocalAnalysis.RankThreeUC.Section12.NonTI
open CFSG.Open
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.Quasithin.H13.isTwoLocal_map_conj' {K : Subgroup G} (hK : IsTwoLocal K) (g : G) :
    IsTwoLocal (K.map (MulAut.conj g).toMonoidHom) := by
  obtain ⟨P, hP, hP2, rfl⟩ := hK
  refine ⟨P.map (MulAut.conj g).toMonoidHom, ?_, hP2.map _, ?_⟩
  · intro hb
    exact hP ((Subgroup.map_eq_bot_iff_of_injective P (MulAut.conj g).injective).mp hb)
  · exact Subgroup.map_normalizer_eq_of_bijective P (MulAut.conj g).bijective

end CFSG.LocalAnalysis.RankThreeUC.Section12.NonTI

namespace CFSG.RankThree.PartTwo.Late
open CFSG
variable {G : Type} [Group G] [Finite G] {K : Subgroup G}

end CFSG.RankThree.PartTwo.Late

namespace CFSG.LocalAnalysis.GLTheoremA.KD264Lie
open CFSG.Open
variable {G : Type*} [Group G] [Finite G]

public theorem _root_.CFSG.HardMathSupport.Solomon.Coordinator.i224_pRank_eq {p : ℕ} (hp : p.Prime) {E : Subgroup G} (hE : IsElemAbelian p E)
    {k : ℕ} (hk : Nat.card E = p ^ k) : CFSG.Open.pRank p E = k := by
  unfold CFSG.Open.pRank
  have hbdd : ∀ j ∈ {k : ℕ | ∃ E' : Subgroup G, E' ≤ E ∧ IsElemAbelian p E' ∧
      Nat.card E' = p ^ k}, j ≤ k := by
    rintro j ⟨E', hE'le, -, hcard⟩
    have hle : Nat.card E' ≤ Nat.card E := Subgroup.card_le_of_le hE'le
    rw [hcard, hk] at hle
    exact (Nat.pow_le_pow_iff_right hp.one_lt).1 hle
  apply le_antisymm
  · exact csSup_le' (fun j hj => hbdd j hj)
  · exact le_csSup ⟨k, fun j hj => hbdd j hj⟩ ⟨E, le_rfl, hE, hk⟩

end CFSG.LocalAnalysis.GLTheoremA.KD264Lie

namespace CFSG.AGLEmbeddingD2
open CFSG.Open
open scoped commutatorElement

public theorem isElemAbelian_closure_pair_of_commute {X : Type*} [Group X] {r : ℕ} {x y : X}
    (hxr : x ^ r = 1) (hyr : y ^ r = 1) (hxy : Commute x y) :
    IsElemAbelian r (Subgroup.closure ({x, y} : Set X)) := by
  have hcomm : ({x, y} : Set X).Pairwise Commute := by
    intro u hu v hv _
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    exacts [Commute.refl _, hxy, hxy.symm, Commute.refl _]
  have := Subgroup.isMulCommutative_closure hcomm
  refine ⟨this, fun g hg => ?_⟩
  induction hg using Subgroup.closure_induction with
  | mem u hu =>
    rcases hu with rfl | rfl
    exacts [hxr, hyr]
  | one => exact one_pow r
  | mul u v hu hv ihu ihv =>
    have huv : Commute u v :=
      congrArg Subtype.val (this.is_comm.comm ⟨u, hu⟩ ⟨v, hv⟩)
    rw [huv.mul_pow, ihu, ihv, one_mul]
  | inv u hu ihu => rw [inv_pow, ihu, inv_one]

end CFSG.AGLEmbeddingD2

namespace CFSG.Quasithin.H13.Ch4.T4213N
open CFSG.Open
open scoped IsMulCommutative Matrix Pointwise
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.ASVolI.shultE67_pCore_le {X N : Subgroup G} (hQN : pCoreOf 2 X ≤ N) :
    CFSG.pCore 2 ↥X ≤ N.subgroupOf X := by
  intro x hx
  exact hQN ⟨x, hx, rfl⟩

end CFSG.Quasithin.H13.Ch4.T4213N

namespace CFSG.LocalAnalysis.RankThreeTheoremC.SmallRankE3
open CFSG.Open
open Subgroup
variable {H : Type} [Group H] [Finite H]

omit [Finite H] in
public theorem l62_isElemAbelian_sup {p : ℕ} {A B : Subgroup H} (hA : IsElemAbelian p A)
    (hB : IsElemAbelian p B) (hAB : ∀ a ∈ A, ∀ b ∈ B, a * b = b * a) :
    IsElemAbelian p (A ⊔ B) := by
  have hAc : ∀ a ∈ A, ∀ a' ∈ A, a * a' = a' * a := fun a ha a' ha' =>
    congrArg Subtype.val (hA.1.is_comm.comm ⟨a, ha⟩ ⟨a', ha'⟩)
  have hBc : ∀ b ∈ B, ∀ b' ∈ B, b * b' = b' * b := fun b hb b' hb' =>
    congrArg Subtype.val (hB.1.is_comm.comm ⟨b, hb⟩ ⟨b', hb'⟩)
  have hcA : A ⊔ B ≤ Subgroup.centralizer (A : Set H) := by
    refine sup_le ?_ ?_
    · intro a ha
      exact Subgroup.mem_centralizer_iff.mpr fun h hh => hAc h hh a ha
    · intro b hb
      exact Subgroup.mem_centralizer_iff.mpr fun h hh => hAB h hh b hb
  have hcB : A ⊔ B ≤ Subgroup.centralizer (B : Set H) := by
    refine sup_le ?_ ?_
    · intro a ha
      exact Subgroup.mem_centralizer_iff.mpr fun h hh => (hAB a ha h hh).symm
    · intro b hb
      exact Subgroup.mem_centralizer_iff.mpr fun h hh => hBc h hh b hb
  have hcS : A ⊔ B ≤ Subgroup.centralizer ((A ⊔ B : Subgroup H) : Set H) := by
    refine sup_le ?_ ?_
    · intro a ha
      refine Subgroup.mem_centralizer_iff.mpr fun h hh => ?_
      exact (Subgroup.mem_centralizer_iff.mp (hcA (SetLike.mem_coe.mp hh)) a ha).symm
    · intro b hb
      refine Subgroup.mem_centralizer_iff.mpr fun h hh => ?_
      exact (Subgroup.mem_centralizer_iff.mp (hcB (SetLike.mem_coe.mp hh)) b hb).symm
  have hcomm : ∀ u ∈ A ⊔ B, ∀ v ∈ A ⊔ B, u * v = v * u := fun u hu v hv =>
    (Subgroup.mem_centralizer_iff.mp (hcS hu) v (SetLike.mem_coe.mpr hv)).symm
  have e : A ⊔ B = ⨆ i : Bool, cond i A B := sup_eq_iSup A B
  refine ⟨⟨⟨fun u v => Subtype.ext (hcomm u u.2 v v.2)⟩⟩, ?_⟩
  intro g hg
  have hg' := hg
  rw [e] at hg'
  refine Subgroup.iSup_induction' (fun i : Bool => cond i A B)
    (C := fun g _ => g ^ p = 1) ?_ (one_pow p) ?_ hg'
  · intro i g hg
    cases i
    · exact hB.2 g hg
    · exact hA.2 g hg
  · intro a b ha hb iha ihb
    have hc : Commute a b := hcomm a (e ▸ ha) b (e ▸ hb)
    rw [hc.mul_pow, iha, ihb, mul_one]

end CFSG.LocalAnalysis.RankThreeTheoremC.SmallRankE3

namespace CFSG.LocalAnalysis.GLTheoremB.MovingAround.Inputs295
open CFSG.Open

public theorem _root_.CFSG.StandardType.ggF4_isElemAbelian_comap {G H : Type*} [Group G] [Group H] {f : G →* H}
    (hf : Function.Injective f) {p : ℕ} {E : Subgroup H} (hE : IsElemAbelian p E) :
    IsElemAbelian p (E.comap f) := by
  refine ⟨⟨⟨fun a b => Subtype.ext (hf ?_)⟩⟩, fun y hy => hf (by rw [map_pow, hE.2 _ hy, map_one])⟩
  have := congrArg Subtype.val (hE.1.is_comm.comm (⟨f a, a.2⟩ : E) ⟨f b, b.2⟩)
  simpa using this

end CFSG.LocalAnalysis.GLTheoremB.MovingAround.Inputs295

namespace CFSG.LocalAnalysis.GLTheoremA.KD264Lie.X2E6
open CFSG.Open

public theorem pRank_eq_of_card_eq {G : Type} [Group G] [Finite G] {p : ℕ} (hp : p.Prime)
    {H : Subgroup G} (hH : IsElemAbelian p H) {n : ℕ} (hn : Nat.card H = p ^ n) :
    CFSG.Open.pRank p H = n := by
  unfold CFSG.Open.pRank
  apply IsGreatest.csSup_eq
  refine ⟨⟨H, le_rfl, hH, hn⟩, ?_⟩
  rintro k ⟨E, hEH, -, hEk⟩
  have h1 : Nat.card E ≤ Nat.card H := Subgroup.card_le_of_le hEH
  rw [hEk, hn] at h1
  exact (Nat.pow_le_pow_iff_right hp.one_lt).1 h1

end CFSG.LocalAnalysis.GLTheoremA.KD264Lie.X2E6

namespace CFSG.PreuniquenessRankFour.Helpers
universe u
open CFSG.Open
open CFSG.Open
open scoped commutatorElement

public theorem charTwo_local_twoCore_selfcentralizing
    {ambient : Type u} [Group ambient] [Finite ambient]
    (hchar : IsCharTwoType ambient) (localGroup : Subgroup ambient) (hlocal : IsTwoLocal localGroup) :
    Subgroup.centralizer (pCore 2 localGroup : Set localGroup) ≤ pCore 2 localGroup := by
  intro member hmember
  have hambient : (member : ambient) ∈ localGroup ⊓ Subgroup.centralizer (pCoreOf 2 localGroup : Set ambient) := by
    refine ⟨member.property, Subgroup.mem_centralizer_iff.mpr ?_⟩
    intro other hother
    obtain ⟨lift, hlift, rfl⟩ := hother
    exact congrArg Subtype.val (Subgroup.mem_centralizer_iff.mp hmember lift hlift)
  have hcore := hchar localGroup hlocal hambient
  exact (Subgroup.mem_map_iff_mem (f := localGroup.subtype) Subtype.val_injective).mp hcore

end CFSG.PreuniquenessRankFour.Helpers

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo.Inputs1719

public theorem r1fo_isElemAbelian_subgroupOf {Y : Type} [Group Y] {V : Subgroup Y}
    (hV2 : CFSG.Open.IsElemAbelian 2 V) (H : Subgroup Y) :
    CFSG.Open.IsElemAbelian 2 (V.subgroupOf H) := by
  refine ⟨⟨⟨fun x y => Subtype.ext (Subtype.ext ?_)⟩⟩, fun x hx => Subtype.ext ?_⟩
  · exact congrArg (fun z : ↥V => (z : Y)) (isMulCommutative_iff.mp hV2.1 ⟨x.1.1, x.2⟩ ⟨y.1.1, y.2⟩)
  · simpa using hV2.2 (x : Y) hx

end CFSG.LocalAnalysis.UniquenessCase.PartTwo.Inputs1719

namespace CFSG.LocalAnalysis.RankThreeTheoremC.GL83P3U3RemarkAux
open CFSG.Open
open Subgroup
open scoped commutatorElement

public theorem false_isElemAbelian_zpowers {p : ℕ} {X : Type} [Group X] {g : X}
    (hg : g ^ p = 1) : IsElemAbelian p (zpowers g) := by
  refine ⟨inferInstance, fun y hy => ?_⟩
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hy
  rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hg, one_zpow]

end CFSG.LocalAnalysis.RankThreeTheoremC.GL83P3U3RemarkAux

namespace CFSG.HardMathSupport.Dickson.Sec6.I1431
open CFSG
open CFSG.Open

public theorem isElemAbelian_range_of_pow_three {A G : Type*} [CommGroup A] [Group G] (f : A →* G)
    (h : ∀ a : A, a ^ 3 = 1) : IsElemAbelian 3 f.range := by
  refine ⟨⟨⟨fun a b => ?_⟩⟩, ?_⟩
  · obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ : (∃ x, f x = a.1) ∧ ∃ y, f y = b.1 := ⟨a.2, b.2⟩
    apply Subtype.ext
    show a.1 * b.1 = b.1 * a.1
    rw [← hx, ← hy, ← map_mul, ← map_mul, mul_comm]
  · rintro _ ⟨x, rfl⟩
    rw [← map_pow, h, map_one]

end CFSG.HardMathSupport.Dickson.Sec6.I1431

namespace CFSG.ComponentClassification.HSFLit.Config
open CFSG
open Subgroup
variable {X : Type} [Group X] [Finite X]

omit [Finite X] in
public theorem not_isCyclic_of_elemAbelian_four {E : Subgroup X} (hE : Open.IsElemAbelian 2 E)
    (hcard : Nat.card E = 4) : ¬ IsCyclic E := by
  intro hc
  obtain ⟨g, hg⟩ := hc.exists_generator
  have hgo : orderOf g = 4 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, hcard]
  have h2 : (g : X) ^ 2 = 1 := hE.2 g g.2
  have : orderOf g ∣ 2 := orderOf_dvd_of_pow_eq_one (Subtype.ext (by simpa using h2))
  rw [hgo] at this
  norm_num at this

end CFSG.ComponentClassification.HSFLit.Config

namespace CFSG.LocalAnalysis.UniquenessCase.UCK
open Subgroup
variable {G : Type*} [Group G]

public theorem _root_.CFSG.Quasithin.H13.NQBlock.le_pCoreOf_of_subgroupOf_normal {p : ℕ} {H N : Subgroup G} (hNH : N ≤ H) (hN : (N.subgroupOf H).Normal)
    (hp : IsPGroup p N) : N ≤ CFSG.Open.pCoreOf p H := by
  have hp' : IsPGroup p (N.subgroupOf H) :=
    hp.of_injective (Subgroup.subgroupOfEquivOfLe hNH).toMonoidHom
      (Subgroup.subgroupOfEquivOfLe hNH).injective
  have h1 : N.subgroupOf H ≤ CFSG.pCore p ↥H := le_sSup ⟨hN, hp'⟩
  have h2 := Subgroup.map_mono (f := H.subtype) h1
  rw [Subgroup.map_subgroupOf_eq_of_le hNH] at h2
  exact h2

end CFSG.LocalAnalysis.UniquenessCase.UCK

namespace CFSG.AGLEmbeddingD2.Tits.GN516.Indep
open scoped Pointwise commutatorElement
open CFSG.Open
variable {G : Type*} [Group G]

public theorem _root_.CFSG.LocalAnalysis.RankThreeUC.S15.exists_k21dData_aux_le_pCoreOf {W Q : Subgroup G} (hQW : Q ≤ W)
    (hn : W ≤ Subgroup.normalizer (Q : Set G)) (hQ : IsPGroup 2 ↥Q) : Q ≤ pCoreOf 2 W := by
  have hnorm : (Q.subgroupOf W).Normal := (Subgroup.normal_subgroupOf_iff_le_normalizer hQW).2 hn
  have hp : IsPGroup 2 ↥(Q.subgroupOf W) := hQ.comap_subtype
  have hle : Q.subgroupOf W ≤ CFSG.pCore 2 ↥W := le_sSup ⟨hnorm, hp⟩
  intro x hx
  exact ⟨⟨x, hQW hx⟩, hle (Subgroup.mem_subgroupOf.2 hx), rfl⟩

end CFSG.AGLEmbeddingD2.Tits.GN516.Indep

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Open
open Subgroup

public theorem s16h_isElemAbelian_top {G : Type*} [Group G] {p : ℕ} {E : Subgroup G}
    (h : IsElemAbelian p E) : IsElemAbelian p (⊤ : Subgroup ↥E) := by
  have : IsMulCommutative ↥E := h.1
  refine ⟨⟨⟨fun a b => Subtype.ext (mul_comm' (a : ↥E) (b : ↥E))⟩⟩,
    fun x _ => Subtype.ext (h.2 (x : ↥E) (x : ↥E).2)⟩

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.LocalAnalysis.UniquenessCase.UCK.Alt36
open Equiv
open Equiv.Perm
variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {p : ℕ} {E : Subgroup (Perm Ω)}

omit [Fintype Ω] [DecidableEq Ω] in
public theorem _root_.CFSG.HardMathSupport.Solomon.Coordinator.i271h_comm_of_mem_elemAbelian (hE : CFSG.Open.IsElemAbelian p E) {a b : Perm Ω} (ha : a ∈ E) (hb : b ∈ E) :
    a * b = b * a := by
  have := hE.1
  exact congrArg Subtype.val (mul_comm' (⟨a, ha⟩ : ↥E) ⟨b, hb⟩)

end CFSG.LocalAnalysis.UniquenessCase.UCK.Alt36

namespace CFSG.ComponentClassification.GMS78
open Subgroup
open CFSG.Open
open scoped MatrixGroups
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.LocalAnalysis.WeakClosure81.b15_S4A_isElemAbelian_sup {H K : Subgroup G} (hH : IsElemAbelian 2 H) (hK : IsElemAbelian 2 K)
    (hHK : K ≤ centralizer (H : Set G)) : IsElemAbelian 2 (H ⊔ K) := by
  have hHc : H ≤ centralizer (H : Set G) := le_centralizer_iff_isMulCommutative.mpr hH.1
  have hKc : K ≤ centralizer (K : Set G) := le_centralizer_iff_isMulCommutative.mpr hK.1
  have hHK' : H ≤ centralizer (K : Set G) := le_centralizer_iff.mp hHK
  have hc : H ⊔ K ≤ centralizer ((H ⊔ K : Subgroup G) : Set G) := by
    rw [le_centralizer_iff]
    exact sup_le (le_centralizer_iff.mp (sup_le hHc hHK))
      (le_centralizer_iff.mp (sup_le hHK' hKc))
  refine ⟨le_centralizer_iff_isMulCommutative.mp hc, fun x hx => ?_⟩
  rw [sup_eq_closure] at hx
  induction hx using closure_induction with
  | mem y hy =>
    rcases hy with hy | hy
    · exact hH.2 y hy
    · exact hK.2 y hy
  | one => exact one_pow 2
  | mul y z hy hz ihy ihz =>
    have hyz : y * z = z * y := by
      rw [← sup_eq_closure] at hy hz
      exact mem_centralizer_iff.mp (hc hz) y hy
    rw [(Commute.mul_pow hyz 2), ihy, ihz, one_mul]
  | inv y hy ihy => rw [inv_pow, ihy, inv_one]

end CFSG.ComponentClassification.GMS78

namespace CFSG.Quasithin.F112R.St84.Sp44
open CFSG.Open
open scoped Matrix IsMulCommutative
variable {G : Type} [Group G] [Finite G] {Q : Subgroup G}

omit [Finite G] in
public theorem _root_.CFSG.LocalAnalysis.UniquenessCase.PartTwo.Small.s1667_kgl2_mul_self_eq_one (hQe : IsElemAbelian 2 Q) (x : ↥Q) : x * x = 1 := by
  have h : (x : G) ^ 2 = 1 := hQe.2 x x.2
  rw [pow_two] at h
  exact Subtype.ext h

end CFSG.Quasithin.F112R.St84.Sp44

namespace CFSG.Open
variable {G : Type*} [Group G] {p : ℕ}

public theorem _root_.CFSG.Quasithin.isElemAbelian_zpowers_of_pow_eq_one {x : G} (hx : x ^ p = 1) : IsElemAbelian p (Subgroup.zpowers x) := by
  refine ⟨⟨⟨fun a b => Subtype.ext ?_⟩⟩, fun y hy => ?_⟩
  · obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.mp a.2
    obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp b.2
    rw [Subgroup.coe_mul, Subgroup.coe_mul, ← hi, ← hj]
    exact (Commute.zpow_zpow_self x i j).eq
  · obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hx, one_zpow]

end CFSG.Open

namespace CFSG.OddStandard.SmallF3.HarrisU33
variable {G : Type*} [Group G]

end CFSG.OddStandard.SmallF3.HarrisU33

namespace CFSG

public theorem isSimpleGroup_SL_two_of_charTwo {K : Type} [Field K] [Finite K] [CharP K 2] (h4 : 4 ≤ Nat.card K) :
    IsSimpleGroup (Matrix.SpecialLinearGroup (Fin 2) K) := by
  have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
  have hc : Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) K) = ⊥ := by
    refine eq_bot_iff.mpr fun A hA => ?_
    obtain ⟨r, hr, hrA⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hA
    rw [Fintype.card_fin] at hr
    have h5 : (r - 1) ^ 2 = 0 := by linear_combination hr + (1 - r) * h2
    have hr1 : r = 1 := sub_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp h5)
    subst hr1
    rw [Subgroup.mem_bot]
    ext i j
    have := congrFun (congrFun hrA i) j
    simpa [Matrix.scalar_apply, Matrix.one_apply] using this.symm
  have : IsSimpleGroup (Matrix.ProjectiveSpecialLinearGroup (Fin 2) K) :=
    Matrix.ProjectiveSpecialLinearGroup.rank_two_simple h4
  exact (QuotientGroup.quotientBot.symm.trans (QuotientGroup.quotientMulEquivOfEq hc.symm) :
    Matrix.SpecialLinearGroup (Fin 2) K ≃* _).isSimpleGroup

end CFSG

namespace CFSG.GH74.L5U5

public theorem _root_.CFSG.ClassicalInvolution.Models.two_ne_zero_of_odd_natCard {F : Type} [Field F] [Finite F] (h : Odd (Nat.card F)) :
    (2 : F) ≠ 0 := by
  intro h2
  have : Fintype F := Fintype.ofFinite F
  have hchar : ringChar F = 2 :=
    CharP.ringChar_of_prime_eq_zero Nat.prime_two (by exact_mod_cast h2)
  have h0 := FiniteField.even_card_iff_char_two.1 hchar
  rw [← Nat.card_eq_fintype_card] at h0
  have h1 : Even (Nat.card F) := Nat.even_iff.2 h0
  exact (Nat.not_even_iff_odd.2 h) h1

end CFSG.GH74.L5U5

namespace CFSG.LocalAnalysis.GLTheoremB.MovingAround
open CFSG.Open
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.LocalAnalysis.RankThreeTheoremC.SmallRankE3.n4_isElemAbelian_subgroupOf {p : ℕ} {K V : Subgroup G} (_hVK : V ≤ K) (hV : IsElemAbelian p V) :
    IsElemAbelian p (V.subgroupOf K) := by
  apply GLTheoremA.elemAbelian_of_comm_exp
  · intro x hx y hy
    apply Subtype.ext
    exact StandardType.a8nr_comm_of_mem hV (Subgroup.mem_subgroupOf.1 hx) (Subgroup.mem_subgroupOf.1 hy)
  · intro x hx
    apply Subtype.ext
    simpa using hV.2 _ (Subgroup.mem_subgroupOf.1 hx)

end CFSG.LocalAnalysis.GLTheoremB.MovingAround

namespace CFSG.QuasithinUnique.Fin257

public theorem _root_.CFSG.HardMathSupport.Solomon.Coordinator.YS08.LieQ.charP_two_of_card_two_pow' {F : Type} [Field F] [Finite F] {f : ℕ} (hF : Nat.card F = 2 ^ f) :
    CharP F 2 := by
  have := Fintype.ofFinite F
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact charP_of_card_eq_prime_pow (f := f) (by rw [← Nat.card_eq_fintype_card, hF])

end CFSG.QuasithinUnique.Fin257

namespace CFSG.RankThreeCoreUniqueness.Helpers
open CFSG.Open
open CFSG.Open
variable {G : Type*} [Group G]

public theorem normal_pGroup_le_pCoreOf (prime : ℕ) (normalGroup localGroup : Subgroup G)
    (hinclusion : normalGroup ≤ localGroup)
    (hnormal : (normalGroup.subgroupOf localGroup).Normal)
    (hpGroup : IsPGroup prime normalGroup) : normalGroup ≤ pCoreOf prime localGroup := by
  have hrestricted : IsPGroup prime (normalGroup.subgroupOf localGroup) :=
    hpGroup.of_equiv (Subgroup.subgroupOfEquivOfLe hinclusion).symm
  have hinternal := normal_pGroup_le_pCore prime (normalGroup.subgroupOf localGroup)
    hnormal hrestricted
  have himage := Subgroup.map_mono (f := localGroup.subtype) hinternal
  rwa [Subgroup.map_subgroupOf_eq_of_le hinclusion] at himage

end CFSG.RankThreeCoreUniqueness.Helpers

namespace CFSG.Quasithin.SBc17
open CFSG.Open
open scoped commutatorElement
variable {G : Type} [Group G]

public theorem map_eq_one_iff_mem_pCoreOf {L : Subgroup G} {S : Type*} [Group S] {α : ↥L →* S}
    (hker : α.ker = CFSG.pCore 2 ↥L) (x : ↥L) : α x = 1 ↔ (x : G) ∈ pCoreOf 2 L := by
  rw [← MonoidHom.mem_ker, hker, ← KGC31.Hex.pCoreOf_subgroupOf', Subgroup.mem_subgroupOf]

end CFSG.Quasithin.SBc17

namespace CFSG

public theorem isPerfect_iff_commutator_eq {X : Type*} [Group X] (P : Subgroup X) :
    Group.IsPerfect ↥P ↔ ⁅P, P⁆ = P := by
  constructor
  · intro h
    rw [← Subgroup.map_subtype_commutator, h.commutator_eq_top, Subgroup.map_top,
      Subgroup.range_subtype]
  · intro h
    refine ⟨?_⟩
    apply Subgroup.map_injective P.subtype_injective
    rw [Subgroup.map_subtype_commutator, h, Subgroup.map_top, Subgroup.range_subtype]

end CFSG

namespace CFSG.GroupTheory
open CFSG.Open
variable {G : Type*} [Group G] {p : ℕ}

public theorem le_pCoreOf_of_le_normalizer' {N H : Subgroup G} (hNH : N ≤ H)
    (hnorm : H ≤ Subgroup.normalizer (N : Set G)) (hp : IsPGroup p N) :
    N ≤ pCoreOf p H :=
  LinearAlgebra.RootGroupSL.le_pCoreOf_of_normal_aux hNH
    ((Subgroup.normal_subgroupOf_iff_le_normalizer hNH).mpr hnorm) hp

end CFSG.GroupTheory

namespace CFSG.StandardType
open CFSG.Open (IsElemAbelian)

public theorem ciaMap {K A : Type*} [Group K] [Group A] (Φ : K →* A)
    (hΦ : Function.Injective Φ) {p : ℕ} {E : Subgroup K} (hE : IsElemAbelian p E) :
    IsElemAbelian p (E.map Φ) ∧ Nat.card (E.map Φ) = Nat.card E := by
  refine ⟨⟨⟨⟨fun a b => ?_⟩⟩, fun x hx => ?_⟩, Subgroup.card_map_of_injective hΦ⟩
  · obtain ⟨_, a, ha, rfl⟩ := a
    obtain ⟨_, b, hb, rfl⟩ := b
    apply Subtype.ext
    have h : a * b = b * a := congrArg Subtype.val (hE.1.is_comm.comm ⟨a, ha⟩ ⟨b, hb⟩)
    show Φ a * Φ b = Φ b * Φ a
    rw [← map_mul, ← map_mul, h]
  · obtain ⟨y, hy, rfl⟩ := hx
    rw [← map_pow, hE.2 y hy, map_one]

end CFSG.StandardType

namespace CFSG.Quasithin
open CFSG.Open
variable {G : Type*} [Group G]

public theorem elemAbelian_comm {E : Subgroup G} (h : IsElemAbelian 2 E) :
    ∀ a ∈ E, ∀ b ∈ E, a * b = b * a := fun a ha b hb =>
  congrArg Subtype.val (h.1.is_comm.comm ⟨a, ha⟩ ⟨b, hb⟩)

end CFSG.Quasithin

namespace CFSG
open scoped MatrixGroups Matrix
variable {F : Type} [Field F]

public theorem slTranspose_mul (A B : SL(3, F)) :
    (A * B).transpose = B.transpose * A.transpose := by
  apply Subtype.ext
  simp [Matrix.SpecialLinearGroup.coe_transpose, Matrix.transpose_mul]

end CFSG

namespace CFSG.Open

public theorem relPPrimeCore_map_mulEquiv {A B : Type*} [Group A] [Group B] (e : A ≃* B)
    (H : Subgroup A) (p : ℕ) :
    relPPrimeCore p (H.map e.toMonoidHom) = (relPPrimeCore p H).map e.toMonoidHom := by
  have hcomp : e.toMonoidHom.comp e.symm.toMonoidHom = MonoidHom.id B := by
    ext x
    simp
  have hmap : ∀ X : Subgroup B, (X.map e.symm.toMonoidHom).map e.toMonoidHom = X := by
    intro X
    rw [Subgroup.map_map, hcomp, Subgroup.map_id]
  apply le_antisymm
  · have h := relPPrimeCore_map_le_of_injective e.symm.toMonoidHom e.symm.injective
      (H.map e.toMonoidHom) p
    have hH : (H.map e.toMonoidHom).map e.symm.toMonoidHom = H := by
      rw [Subgroup.map_map]
      have hcomp' : e.symm.toMonoidHom.comp e.toMonoidHom = MonoidHom.id A := by
        ext x
        simp
      rw [hcomp', Subgroup.map_id]
    rw [hH] at h
    calc relPPrimeCore p (H.map e.toMonoidHom)
        = ((relPPrimeCore p (H.map e.toMonoidHom)).map e.symm.toMonoidHom).map
            e.toMonoidHom := (hmap _).symm
      _ ≤ (relPPrimeCore p H).map e.toMonoidHom := Subgroup.map_mono h
  · exact relPPrimeCore_map_le_of_injective e.toMonoidHom e.injective H p

end CFSG.Open

namespace CFSG.SeitzReduction.LinearPilot.InvPlacement
open scoped commutatorElement
variable {K : Type*} [Field K]

public theorem _root_.CFSG.SeitzReduction.LinearPilot.eq_of_pow_two_pow_eq_of_charTwo [CharP K 2] {x y : K} {e : ℕ} (h : x ^ 2 ^ e = y ^ 2 ^ e) : x = y :=
  iterateFrobenius_inj K 2 e (by rw [iterateFrobenius_def, iterateFrobenius_def]; exact h)

end CFSG.SeitzReduction.LinearPilot.InvPlacement

namespace CFSG.RankThree.PartOne.Torsion37
open Subgroup
open scoped commutatorElement
variable {G : Type*} [Group G]

public theorem card_sup_of_commute_disjoint {K L : Subgroup G}
    (hcomm : ∀ k ∈ K, ∀ l ∈ L, k * l = l * k) (hdisj : Disjoint K L) :
    Nat.card ↥(K ⊔ L) = Nat.card K * Nat.card L := by
  have comm : ∀ (m : K) (n : L), Commute (K.subtype m) (L.subtype n) :=
    fun m n => hcomm m m.2 n n.2
  have hinj := (MonoidHom.noncommCoprod_injective K.subtype L.subtype comm).2
    ⟨K.subtype_injective, L.subtype_injective, by simpa [Subgroup.range_subtype] using hdisj⟩
  have hrange := MonoidHom.noncommCoprod_range K.subtype L.subtype comm
  rw [Subgroup.range_subtype, Subgroup.range_subtype] at hrange
  rw [← hrange, ← Nat.card_prod]
  exact (Nat.card_congr (MonoidHom.ofInjective hinj).toEquiv).symm

end CFSG.RankThree.PartOne.Torsion37

namespace CFSG.HardMathSupport.Solomon.Coordinator.YS08.LieQ
variable {q : ℕ} [Fact q.Prime]

public theorem isPGroup_of_forall_coprime {G : Type*} [Group G] [Finite G]
    (h : ∀ x : G, Nat.Coprime (orderOf x) q → x = 1) : IsPGroup q G := by
  rw [IsPGroup.iff_card]
  refine ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd Nat.card_pos.ne' ?_⟩
  intro r hr hdvd
  by_contra hrq
  have : Fact r.Prime := ⟨hr⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := G) r hdvd
  have hcop : Nat.Coprime (orderOf x) q := by
    rw [hx]
    exact (Nat.coprime_primes hr Fact.out).2 hrq
  have h1 := h x hcop
  rw [h1, orderOf_one] at hx
  exact hr.one_lt.ne hx

end CFSG.HardMathSupport.Solomon.Coordinator.YS08.LieQ

namespace CFSG.LocalAnalysis.GLTheoremA.S11

public theorem y10xD_tlr_bdd {Δ : Type} [Group Δ] [Finite Δ] {r : ℕ} (hr : r.Prime) :
    BddAbove {k | ∃ H : Subgroup Δ, CFSG.Open.IsTwoLocal H ∧ CFSG.Open.pRank r H = k} := by
  refine ⟨Nat.card Δ, ?_⟩
  rintro k ⟨H, -, rfl⟩
  exact y10xD_pRank_le_card hr H

end CFSG.LocalAnalysis.GLTheoremA.S11

namespace CFSG.Quasithin.EmptyFaithfulMultiple.C421
open CFSG.Open
variable {G : Type} [Group G] [Finite G] {I : Subgroup G}

omit [Finite G] in
public theorem _root_.CFSG.Quasithin.H13.KGFFZ.mem_pCore_iff' {k : ↥I} : k ∈ Open.pCore 2 ↥I ↔ (k : G) ∈ pCoreOf 2 I := by
  constructor
  · intro h
    exact ⟨k, h, rfl⟩
  · rintro ⟨k', hk', he⟩
    have : k' = k := Subtype.ext he
    rwa [← this]

end CFSG.Quasithin.EmptyFaithfulMultiple.C421

namespace CFSG.OddStandard.SmallF3.Omega
open Subgroup
variable {G : Type} [Group G]

public theorem ffOutFFRankAutRed_le_pRank [Finite G] {H E : Subgroup G} (hle : E ≤ H)
    (hel : CFSG.Open.IsElemAbelian 2 E) {k : ℕ} (hk : Nat.card E = 2 ^ k) :
    k ≤ CFSG.Open.pRank 2 H :=
  le_csSup (QuasithinUnique.rankSet_bddAbove H) ⟨E, hle, hel, hk⟩

end CFSG.OddStandard.SmallF3.Omega

namespace CFSG.AGLEmbedding.ChevOuter.U38

public theorem _root_.CFSG.StandardType.isElemAbelian_range_of_comm {A H : Type*} [Group A] [Group H] (hcomm : ∀ a b : A, a * b = b * a)
    (hexp : ∀ a : A, a ^ 3 = 1) (f : A →* H) : CFSG.Open.IsElemAbelian 3 f.range := by
  refine ⟨⟨⟨fun a b => ?_⟩⟩, fun y hy => ?_⟩
  · obtain ⟨x, hx⟩ := MonoidHom.mem_range.1 a.2
    obtain ⟨z, hz⟩ := MonoidHom.mem_range.1 b.2
    apply Subtype.ext
    change (a : H) * b = b * a
    rw [← hx, ← hz, ← map_mul, ← map_mul, hcomm]
  · obtain ⟨x, rfl⟩ := MonoidHom.mem_range.1 hy
    rw [← map_pow, hexp, map_one]

end CFSG.AGLEmbedding.ChevOuter.U38

namespace CFSG.RankThree.PartTwo.Sec6
open scoped commutatorElement Pointwise
variable {G : Type*} [Group G]

public theorem commutator_self_eq_of_isPerfect {L : Subgroup G} (hL : Group.IsPerfect L) :
    ⁅L, L⁆ = L := by
  have h := congrArg (Subgroup.map L.subtype) hL.commutator_eq_top
  rw [commutator_def, Subgroup.map_commutator, ← MonoidHom.range_eq_map,
    Subgroup.range_subtype] at h
  exact h

end CFSG.RankThree.PartTwo.Sec6

namespace CFSG.OddStandard.SmallF3.Omega
open Subgroup

public theorem local_card_le_sq_inf_cent {G : Type} [Group G] [Finite G] {E : Subgroup G}
    (hE : CFSG.Open.IsElemAbelian 2 E) {v : G}
    (hnorm : ∀ e ∈ E, v * e * v⁻¹ ∈ E) (hv2 : v * v = 1) :
    Nat.card E ≤ Nat.card ↥(E ⊓ centralizer ({v} : Set G)) *
      Nat.card ↥(E ⊓ centralizer ({v} : Set G)) := by
  have hvv : v * v = 1 := hv2
  have hvinv : v⁻¹ = v := inv_eq_of_mul_eq_one_left hv2
  have hvE : ∀ e ∈ E, v * e * v ∈ E := fun e he => by
    simpa [hvinv] using hnorm e he
  let φ : E →* E :=
    { toFun := fun e => ⟨(e : G) * (v * (e : G) * v), E.mul_mem e.2 (hvE (e : G) e.2)⟩
      map_one' := Subtype.ext (by
        change (1 : G) * (v * 1 * v) = 1
        rw [one_mul, mul_one, hvv])
      map_mul' := fun s t => Subtype.ext (by
        change (s : G) * t * (v * ((s : G) * t) * v) =
          (s : G) * (v * s * v) * (t * (v * t * v))
        have hc := ClassicalInvolution.Generic.DeltaClosure.comm_of_mem_elemAbelian hE t.2 (hvE s s.2)
        have h1 : v * ((s : G) * t) * v = (v * s * v) * (v * t * v) := by
          calc v * ((s : G) * t) * v = v * s * (v * v) * t * v := by rw [hvv]; group
            _ = (v * s * v) * (v * t * v) := by group
        rw [h1]
        calc (s : G) * t * ((v * s * v) * (v * t * v))
            = s * (t * (v * s * v)) * (v * t * v) := by group
          _ = s * ((v * s * v) * t) * (v * t * v) := by rw [hc]
          _ = s * (v * s * v) * (t * (v * t * v)) := by group) }
  set F := E ⊓ centralizer ({v} : Set G) with hF
  have hmemF : ∀ e : E, v * (e : G) * v = e → (e : G) ∈ F := fun e he => by
    refine Subgroup.mem_inf.mpr ⟨e.2, Subgroup.mem_centralizer_singleton_iff.mpr ?_⟩
    calc (e : G) * v = (v * e * v) * v := by rw [he]
      _ = v * e * (v * v) := by group
      _ = v * e := by rw [hvv, mul_one]
  have hker : φ.ker ≤ F.subgroupOf E := fun e he => by
    have h1 : (e : G) * (v * e * v) = 1 := congrArg Subtype.val (MonoidHom.mem_ker.mp he)
    rw [Subgroup.mem_subgroupOf]
    apply hmemF
    rw [eq_inv_of_mul_eq_one_right h1, local_u_inv hE e.2]
  have hrange : φ.range ≤ F.subgroupOf E := by
    rintro _ ⟨e, rfl⟩
    rw [Subgroup.mem_subgroupOf]
    apply hmemF
    change v * ((e : G) * (v * e * v)) * v = (e : G) * (v * e * v)
    have hc := ClassicalInvolution.Generic.DeltaClosure.comm_of_mem_elemAbelian hE e.2 (hvE e e.2)
    calc v * ((e : G) * (v * e * v)) * v = v * ((v * e * v) * e) * v := by rw [hc]
      _ = (v * v) * e * v * e * v := by group
      _ = e * v * e * v := by rw [hvv, one_mul]
      _ = e * (v * e * v) := by group
  have hcardF : Nat.card (F.subgroupOf E) = Nat.card F :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe inf_le_left).toEquiv
  rw [← hcardF, ← Subgroup.card_mul_index φ.ker, Subgroup.index_ker]
  exact Nat.mul_le_mul (Subgroup.card_le_of_le hker) (Subgroup.card_le_of_le hrange)

end CFSG.OddStandard.SmallF3.Omega

namespace CFSG.HardMathSupport.Foote.E27

public theorem factorization_three_of_eq {n k m : ℕ} (h : n = 3 ^ k * m) (hm : ¬ 3 ∣ m) :
    n.factorization 3 = k := by
  have hm0 : m ≠ 0 := by rintro rfl; exact hm (dvd_zero 3)
  rw [h, Nat.factorization_mul (by positivity) hm0, add_apply,
    Nat.Prime.factorization_pow Nat.prime_three, Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd hm, add_zero]

end CFSG.HardMathSupport.Foote.E27

namespace CFSG.LocalAnalysis.GLTheoremB
open CFSG.Open
variable {G : Type} [Group G] [Finite G] {p : ℕ}

omit [Finite G] in
public theorem _root_.CFSG.LocalAnalysis.GLTheoremA.isElemAbelian_le_centralizer {B : Subgroup G} (hB : IsElemAbelian p B) {b : G} (hb : b ∈ B) :
    B ≤ Subgroup.centralizer ({b} : Set G) := fun _ hb' =>
  Subgroup.mem_centralizer_singleton_iff.2 (StandardType.a8nr_comm_of_mem hB hb' hb)

end CFSG.LocalAnalysis.GLTheoremB

namespace CFSG.LocalAnalysis.RankThreeUC.S15.K37H
open CFSG.Open
variable {X : Type} [Group X] [Finite X]

omit [Finite X] in
public theorem _root_.CFSG.LocalAnalysis.GLTheoremA.S10.lemma103_le_normalizer_of_comm {p : ℕ} {B E : Subgroup X} (hB : IsElemAbelian p B)
    (hEB : E ≤ B) : B ≤ Subgroup.normalizer (E : Set X) := by
  intro b hb
  have := hB.1
  refine Subgroup.centralizer_le_normalizer (E : Set X)
    (Subgroup.mem_centralizer_iff.2 fun e he => ?_)
  have h : (⟨e, hEB he⟩ : B) * ⟨b, hb⟩ = ⟨b, hb⟩ * ⟨e, hEB he⟩ := mul_comm' _ _
  exact congrArg Subtype.val h

end CFSG.LocalAnalysis.RankThreeUC.S15.K37H

namespace CFSG.LocalAnalysis.GLTheoremB.MovingAround.Lemma1315b
open CFSG.Open
variable {G : Type} [Group G]

public theorem isPGroup_of_elemAbelian {p : ℕ} [Fact p.Prime] {E : Subgroup G} (hE : IsElemAbelian p E) :
    IsPGroup p E := fun g => ⟨1, by
  rw [pow_one]
  exact Subtype.ext (hE.2 g.1 g.2)⟩

end CFSG.LocalAnalysis.GLTheoremB.MovingAround.Lemma1315b

namespace CFSG.LocalAnalysis.GLTheoremA

public theorem d3f_isElemAbelian_map {G H : Type*} [Group G] [Group H] (f : G ≃* H) {A : Subgroup G}
    (hA : CFSG.Open.IsElemAbelian 3 A) : CFSG.Open.IsElemAbelian 3 (A.map f.toMonoidHom) := by
  refine ⟨⟨⟨fun a b => ?_⟩⟩, ?_⟩
  · obtain ⟨_, ⟨a', ha', rfl⟩⟩ := a
    obtain ⟨_, ⟨b', hb', rfl⟩⟩ := b
    apply Subtype.ext
    simp only [Subgroup.coe_mul]
    change f a' * f b' = f b' * f a'
    rw [← map_mul, ← map_mul, d3f_commute hA ha' hb']
  · rintro _ ⟨x, hx, rfl⟩
    change f x ^ 3 = 1
    rw [← map_pow, hA.2 x hx, map_one]

end CFSG.LocalAnalysis.GLTheoremA

namespace CFSG.LocalAnalysis.RankThreeTheoremC
open CFSG.Open
open Subgroup
variable {G : Type} [Group G] [Finite G]

public theorem rk2_three_le_pRank_centralizer {U E : Subgroup G} (hE : IsElemAbelian 3 E)
    (hE27 : Nat.card E = 27) (hUE : U ≤ E) {u : G} (hu : u ∈ U) :
    3 ≤ CFSG.Open.pRank 3 (centralizer ({u} : Set G)) :=
  GLTheoremA.S11.y10xE_le_pRank Nat.prime_three (rk2_le_centralizer_of_mem hE (hUE hu)) hE
    (by rw [hE27]; norm_num)

end CFSG.LocalAnalysis.RankThreeTheoremC

namespace CFSG.Quasithin
open CFSG.Open
variable {G : Type*} [Group G]

public theorem elemAbelian_sq {E : Subgroup G} (h : IsElemAbelian 2 E) : ∀ e ∈ E, e * e = 1 := fun e he => by
  simpa [sq] using h.2 e he

end CFSG.Quasithin

namespace CFSG.AGLEmbedding
open CFSG.Open

public theorem _root_.CFSG.AGLEmbedding.ChevOuterD48.rank_le_of_sylow_card {G : Type*} [Group G] [Finite G] {p k : ℕ} [Fact p.Prime]
    (S : Subgroup G) (hS : Nat.card S = p ^ (Nat.card G).factorization p)
    (h : ∀ E : Subgroup G, E ≤ S → IsElemAbelian p E → Nat.card E ≤ p ^ k)
    (E : Subgroup G) (hE : IsElemAbelian p E) : Nat.card E ≤ p ^ k := by
  have hEp : IsPGroup p E := fun x => ⟨1, Subtype.ext (by simpa using hE.2 x.1 x.2)⟩
  obtain ⟨Q, hEQ⟩ := hEp.exists_le_sylow
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G Q (Sylow.ofCard S hS)
  have hQ : ((g • Q : Sylow p G) : Subgroup G) =
      (Q : Subgroup G).map (MulAut.conj g).toMonoidHom := by
    rw [Sylow.smul_def, Sylow.pointwise_smul_def, Subgroup.pointwise_smul_def]
    rfl
  have hle : E.map (MulAut.conj g).toMonoidHom ≤ S := by
    have := Subgroup.map_mono (f := (MulAut.conj g).toMonoidHom) hEQ
    rw [← hQ, hg] at this
    exact this
  have hf : Function.Injective (MulAut.conj g).toMonoidHom := (MulAut.conj g).injective
  have := h _ hle (isElemAbelian_of_equiv_le hE le_rfl (Subgroup.equivMapOfInjective E _ hf).symm)
  rwa [Subgroup.card_map_of_injective hf] at this

end CFSG.AGLEmbedding

namespace CFSG.QuasithinUnique.Setup.Campbell

public theorem _root_.CFSG.Quasithin.H13.A7.pCoreOf_eq_map_cfsgPCore {E : Type*} [Group E] (p : ℕ) (X : Subgroup E) :
    CFSG.Open.pCoreOf p X = (CFSG.pCore p X).map X.subtype := by
  unfold CFSG.Open.pCoreOf
  with_reducible rfl

end CFSG.QuasithinUnique.Setup.Campbell

namespace CFSG.LocalAnalysis.GLTheoremB.Prop95Parts.L97
open CFSG.Open
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.Quasithin.Stroth.mem_pCoreOf_iff_mem_pCore {M : Subgroup G} {x : ↥M} :
    (x : G) ∈ pCoreOf 2 M ↔ x ∈ CFSG.pCore 2 ↥M := by
  unfold pCoreOf
  exact Subgroup.mem_map_iff_mem M.subtype_injective

end CFSG.LocalAnalysis.GLTheoremB.Prop95Parts.L97

namespace CFSG.RankThree.PartTwo.Sec13.F135Last

public theorem r3_isElemAbelian_map {M N : Type*} [Group M] [Group N] (f : M →* N) {A : Subgroup M}
    {p : ℕ} (hA : CFSG.Open.IsElemAbelian p A) : CFSG.Open.IsElemAbelian p (A.map f) := by
  unfold CFSG.Open.IsElemAbelian at hA ⊢
  obtain ⟨hcomm, hpow⟩ := hA
  refine ⟨Subgroup.map_isMulCommutative A f, ?_⟩
  rintro _ ⟨a, ha, rfl⟩
  rw [← map_pow, hpow a ha, map_one]

end CFSG.RankThree.PartTwo.Sec13.F135Last

namespace CFSG

public theorem _root_.CFSG.SectionRank.charP_of_natCard_eq_pow {F : Type} [Field F] [Finite F] {p f : ℕ} [Fact p.Prime]
    (h : Nat.card F = p ^ f) : CharP F p := by
  have := Fintype.ofFinite F
  exact charP_of_card_eq_prime_pow (by rwa [← Nat.card_eq_fintype_card])

end CFSG

namespace CFSG.AGLEmbedding
open CFSG.Open
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.LocalAnalysis.GLTheoremB.MovingAround.Sec12c.join_zpowers_isElemAbelian {A : Subgroup G} {z : G}
    (hA : IsElemAbelian 3 A) (hz3 : z ^ 3 = 1) (hzA : ∀ a ∈ A, a * z = z * a) :
    IsElemAbelian 3 (A ⊔ Subgroup.zpowers z) := by
  have hAc : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a := fun a ha b hb =>
    congrArg Subtype.val (hA.1.is_comm.comm ⟨a, ha⟩ ⟨b, hb⟩)
  set k : Set G := (A : Set G) ∪ (Subgroup.zpowers z : Set G) with hk
  have hcomm : k.Pairwise Commute := by
    intro x hx y hy _
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact hAc x hx y hy
    · obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
      exact Commute.zpow_right (hzA x hx) j
    · obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
      exact Commute.zpow_left (hzA y hy).symm j
    · obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
      obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
      exact Commute.zpow_zpow_self z i j
  have heq : A ⊔ Subgroup.zpowers z = Subgroup.closure k := Subgroup.sup_eq_closure _ _
  refine ⟨heq ▸ Subgroup.isMulCommutative_closure hcomm, fun x hx => ?_⟩
  rw [heq] at hx
  induction hx using Subgroup.closure_induction with
  | mem y hy =>
    rcases hy with hy | hy
    · exact hA.2 y hy
    · obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hz3, one_zpow]
  | one => exact one_pow 3
  | mul a b ha hb iha ihb =>
    have hab : Commute a b := by
      have := Subgroup.isMulCommutative_closure hcomm
      exact congrArg Subtype.val (this.is_comm.comm ⟨a, ha⟩ ⟨b, hb⟩)
    rw [hab.mul_pow, iha, ihb, one_mul]
  | inv a ha iha => rw [inv_pow, iha, inv_one]

end CFSG.AGLEmbedding

namespace CFSG.LocalAnalysis.GLTheoremB.MovingAround.Claims139b

public theorem isMulCommutative_of_card_le_three {H : Type*} [Group H] [Finite H] (h : Nat.card H ≤ 3) :
    IsMulCommutative H := by
  have hpos : 0 < Nat.card H := Nat.card_pos
  interval_cases hc : Nat.card H
  · have : Subsingleton H := (Finite.card_le_one_iff_subsingleton).1 hc.le
    exact ⟨⟨fun a b => Subsingleton.elim _ _⟩⟩
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have := isCyclic_of_prime_card hc
    infer_instance
  · have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have := isCyclic_of_prime_card hc
    infer_instance

end CFSG.LocalAnalysis.GLTheoremB.MovingAround.Claims139b

namespace CFSG.Quasithin.H
open CFSG.Open
variable {G : Type*} [Group G]

public theorem exists_card_eq_two_pow_of_isElemAbelian [Finite G] {E : Subgroup G}
    (hE : IsElemAbelian 2 E) : ∃ k : ℕ, Nat.card E = 2 ^ k := by
  have : IsPGroup 2 E := fun x => ⟨1, Subtype.ext (by simpa using hE.2 x.1 x.2)⟩
  exact (IsPGroup.iff_card (p := 2)).mp this

end CFSG.Quasithin.H

namespace CFSG.ClassicalInvolution.Asc77.Lemma52Proof
open CFSG
open CFSG.Open
open scoped commutatorElement
variable {G : Type} [Group G]

public theorem le_centralizer_of_mem {B : Subgroup G} (hB : IsElemAbelian 2 B) {c : G} (hcB : c ∈ B) :
    B ≤ Subgroup.centralizer ({c} : Set G) := fun b hb =>
  Subgroup.mem_centralizer_singleton_iff.mpr
    (congrArg Subtype.val (hB.1.is_comm.comm (⟨b, hb⟩ : B) ⟨c, hcB⟩))

end CFSG.ClassicalInvolution.Asc77.Lemma52Proof

namespace CFSG.LargeEvenClassification.Helpers
universe groupUniverse
open CFSG.Open
open CFSG.Open

public theorem _root_.CFSG.RankThreeCoreUniqueness.Helpers.pCoreOf_le {Ambient : Type groupUniverse} [Group Ambient] (prime : ℕ)
    (Local : Subgroup Ambient) : pCoreOf prime Local ≤ Local := by
  intro element helement
  obtain ⟨preimage, _, hpreimage⟩ := helement
  exact hpreimage ▸ preimage.property

end CFSG.LargeEvenClassification.Helpers

namespace CFSG.OddStandard.Solomon75.Sec6SigOdd
open Subgroup
open CFSG
open CFSG.Open
open scoped Pointwise
variable {A : Type*} {B : Type*} [Group A] [Group B]

public theorem isElemAbelian_prod {H : Subgroup A} {K : Subgroup B} (hH : IsElemAbelian 2 H)
    (hK : IsElemAbelian 2 K) : IsElemAbelian 2 (H.prod K) :=
  EvenSporadicStandard.HNRecog.Section3.gzNo_isElemAbelian fun x hx =>
    Prod.ext (by rw [Prod.pow_fst, Prod.fst_one]; exact hH.2 _ hx.1)
      (by rw [Prod.pow_snd, Prod.snd_one]; exact hK.2 _ hx.2)

end CFSG.OddStandard.Solomon75.Sec6SigOdd

namespace CFSG.HardMathSupport.Dickson.I271
open CFSG.Open

public theorem isElemAbelian_of_map_injective' {X Y : Type*} [Group X] [Group Y] {f : X →* Y}
    (hf : Function.Injective f) {p : ℕ} {P : Subgroup X} (hP : IsElemAbelian p (P.map f)) :
    IsElemAbelian p P := by
  refine ⟨⟨⟨fun a b => Subtype.ext (hf ?_)⟩⟩, fun x hx => hf ?_⟩
  · rw [Subgroup.coe_mul, Subgroup.coe_mul, map_mul, map_mul]
    exact congrArg Subtype.val
      (hP.1.is_comm.comm ⟨f a, a, a.2, rfl⟩ ⟨f b, b, b.2, rfl⟩)
  · rw [map_pow, map_one]
    exact hP.2 _ ⟨x, hx, rfl⟩

end CFSG.HardMathSupport.Dickson.I271

namespace CFSG.LieType.SeitzGeneration.ExcHigh

public theorem natCast_ne_zero_of_not_dvd_card {K : Type} [Field K] [Finite K] {p : ℕ} (hp : p.Prime)
    (hpK : ¬ p ∣ Nat.card K) : (p : K) ≠ 0 := by
  classical
  intro h0
  have : Fintype K := Fintype.ofFinite K
  obtain ⟨n, hℓ, hn⟩ := FiniteField.card K (ringChar K)
  have hK : Nat.card K = ringChar K ^ (n : ℕ) := by rw [Nat.card_eq_fintype_card]; exact hn
  have hd : ringChar K ∣ p := ringChar.dvd h0
  have hℓp : ringChar K = p := (Nat.prime_dvd_prime_iff_eq hℓ hp).1 hd
  exact hpK (by rw [hK, ← hℓp]; exact dvd_pow_self _ n.ne_zero)

end CFSG.LieType.SeitzGeneration.ExcHigh

namespace CFSG.Quasithin.RonanD33
open Subgroup
open CFSG.Open
open scoped commutatorElement
variable {G : Type*} [Group G]

public theorem mem_pCoreOf {H : Subgroup G} {x : G} :
    x ∈ pCoreOf 2 H ↔ ∃ hx : x ∈ H, (⟨x, hx⟩ : ↥H) ∈ CFSG.pCore 2 ↥H := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.2, hy⟩
  · rintro ⟨hx, h⟩
    exact ⟨⟨x, hx⟩, h, rfl⟩

end CFSG.Quasithin.RonanD33

namespace CFSG.LocalAnalysis.EvenBN.LinearThree
open Subgroup
open CFSG.Open (IsElemAbelian)
variable {G : Type*} [Group G]

public theorem isElemAbelian_of_forall {E : Subgroup G} (hc : ∀ x ∈ E, ∀ y ∈ E, x * y = y * x)
    (h2 : ∀ x ∈ E, x ^ 2 = 1) : IsElemAbelian 2 E :=
  ⟨⟨⟨fun x y => Subtype.ext (hc x x.2 y y.2)⟩⟩, h2⟩

end CFSG.LocalAnalysis.EvenBN.LinearThree

namespace CFSG.KC.FixBoundK

public theorem isElemAbelian_of_map {G H : Type*} [Group G] [Group H] {f : G →* H}
    (hf : Function.Injective f) {E : Subgroup G} (h : CFSG.Open.IsElemAbelian 2 (E.map f)) :
    CFSG.Open.IsElemAbelian 2 E := by
  refine ⟨⟨⟨fun a b => Subtype.ext (hf ?_)⟩⟩, fun x hx => hf ?_⟩
  · rw [Subgroup.coe_mul, Subgroup.coe_mul, map_mul, map_mul]
    exact congrArg Subtype.val (h.1.is_comm.comm ⟨f a, Subgroup.mem_map_of_mem f a.2⟩
      ⟨f b, Subgroup.mem_map_of_mem f b.2⟩)
  · rw [map_pow, map_one]
    exact h.2 _ (Subgroup.mem_map_of_mem f hx)

end CFSG.KC.FixBoundK

namespace CFSG.KC.FixBoundK

public theorem isElemAbelian_map {G H : Type*} [Group G] [Group H] (f : G →* H) {E : Subgroup G}
    (h : CFSG.Open.IsElemAbelian 2 E) : CFSG.Open.IsElemAbelian 2 (E.map f) := by
  refine ⟨⟨⟨fun a b => ?_⟩⟩, ?_⟩
  · obtain ⟨_, x, hx, rfl⟩ := a
    obtain ⟨_, y, hy, rfl⟩ := b
    apply Subtype.ext
    change f x * f y = f y * f x
    rw [← map_mul, ← map_mul]
    exact congrArg f (congrArg Subtype.val (h.1.is_comm.comm ⟨x, hx⟩ ⟨y, hy⟩))
  · rintro _ ⟨x, hx, rfl⟩
    rw [← map_pow, h.2 x hx, map_one]

end CFSG.KC.FixBoundK

namespace CFSG.RankThree.S4Free
open Subgroup
open CFSG.Open
variable {G : Type*} [Group G]

public theorem isElemAbelian_map {H : Type*} [Group H] {A : Subgroup G} (hA : IsElemAbelian 2 A)
    (f : G →* H) : IsElemAbelian 2 (A.map f) := by
  obtain ⟨hc, hsq⟩ := hA
  refine ⟨Subgroup.map_isMulCommutative A f, ?_⟩
  rintro _ ⟨a, ha, rfl⟩
  rw [← map_pow, hsq a ha, map_one]

end CFSG.RankThree.S4Free

namespace CFSG.QuasithinUnique.C1
open CFSG.Open
open Subgroup
open scoped commutatorElement
variable {G : Type*} [Group G]

public theorem le_pCoreOf_of_normalized {N K : Subgroup G} (hNK : N ≤ K)
    (hK : K ≤ normalizer (N : Set G)) (hN : IsPGroup 2 N) : N ≤ pCoreOf 2 K :=
  CFSG.RankThreeCoreUniqueness.Helpers.normal_pGroup_le_pCoreOf 2 N K hNK
    ((Subgroup.normal_subgroupOf_iff_le_normalizer hNK).mpr hK) hN

end CFSG.QuasithinUnique.C1

namespace CFSG.ComponentClassification.Asc76.L26
open Subgroup
open CFSG.Open
open scoped commutatorElement Pointwise
variable {G : Type} [Group G]

omit [Group G] in
public theorem isElemAbelian_of_mulEquiv {G G' : Type*} [Group G] [Group G'] {p : ℕ} {A : Subgroup G}
    {B : Subgroup G'} (e : A ≃* B) (hA : IsElemAbelian p A) : IsElemAbelian p B := by
  have := hA.1
  refine ⟨⟨⟨fun a b => e.symm.injective ?_⟩⟩, fun y hy => ?_⟩
  · rw [map_mul, map_mul, mul_comm' (e.symm a) (e.symm b)]
  · have h1 := hA.2 _ (e.symm ⟨y, hy⟩).2
    have h2 : (e.symm ⟨y, hy⟩) ^ p = 1 := Subtype.ext (by rw [Subgroup.coe_pow]; exact h1)
    have h3 : (⟨y, hy⟩ : B) ^ p = 1 := by
      rw [← e.apply_symm_apply ⟨y, hy⟩, ← map_pow, h2, map_one]
    have h4 := congrArg Subtype.val h3
    rwa [Subgroup.coe_pow] at h4

end CFSG.ComponentClassification.Asc76.L26

namespace CFSG.ClassicalInvolution
open scoped MatrixGroups commutatorElement
variable {F : Type*} [Field F]

public theorem exists_ne_zero_sq_ne_one [Finite F] (h4 : 4 ≤ Nat.card F) :
    ∃ a : F, a ≠ 0 ∧ a ^ 2 ≠ 1 := by
  classical
  by_contra hcon
  have hall : ∀ a : F, a ≠ 0 → a ^ 2 = 1 := by
    intro a ha
    by_contra h
    exact hcon ⟨a, ha, h⟩
  have hsub : (Set.univ : Set F) ⊆ (({0, 1, -1} : Finset F) : Set F) := by
    intro a _
    by_cases ha : a = 0
    · simp [ha]
    · have h := hall a ha
      rw [pow_two] at h
      rcases mul_self_eq_one_iff.mp h with h | h <;> simp [h]
  have hle := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
  rw [Set.ncard_univ, Set.ncard_coe_finset] at hle
  have h3 : ({0, 1, -1} : Finset F).card ≤ 3 := Finset.card_le_three
  omega

end CFSG.ClassicalInvolution

namespace CFSG.LocalAnalysis.RankThreeTheoremC.KFactProofs.Campbell
open CFSG.Open
open Subgroup
open scoped Pointwise
variable {A : Type} [Group A] [Finite A] {X : Subgroup A}

omit [Finite A] in
public theorem le_pCoreOf_of_normalizes {X N : Subgroup A} (hN2 : IsPGroup 2 N) (hNX : N ≤ X)
    (hnorm : X ≤ normalizer (N : Set A)) : N ≤ pCoreOf 2 X := by
  have hnormal : (N.subgroupOf X).Normal :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer hNX).2 hnorm
  have hp : IsPGroup 2 (N.subgroupOf X) :=
    hN2.of_equiv (Subgroup.subgroupOfEquivOfLe hNX).symm
  have hle : N.subgroupOf X ≤ CFSG.pCore 2 ↥X := le_sSup ⟨hnormal, hp⟩
  have h2 := Subgroup.map_mono (f := X.subtype) hle
  rwa [Subgroup.map_subgroupOf_eq_of_le hNX] at h2

end CFSG.LocalAnalysis.RankThreeTheoremC.KFactProofs.Campbell

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo.TwelveThirteen
open Subgroup
open CFSG.Open

public theorem isElemAbelian_of_map {G H : Type} [Group G] [Group H] {f : G →* H}
    (hf : Function.Injective f) {p : ℕ} {A : Subgroup G} (hA : IsElemAbelian p (A.map f)) :
    IsElemAbelian p A := by
  refine ⟨⟨⟨fun a b => Subtype.ext (hf ?_)⟩⟩, fun x hx => hf ?_⟩
  · have h := congrArg Subtype.val (hA.1.is_comm.comm ⟨f a, Subgroup.mem_map_of_mem f a.2⟩
      ⟨f b, Subgroup.mem_map_of_mem f b.2⟩)
    simp only [Subgroup.coe_mul] at h
    simp only [Subgroup.coe_mul, map_mul]
    exact h
  · rw [map_pow, hA.2 (f x) (Subgroup.mem_map_of_mem f hx), map_one]

end CFSG.LocalAnalysis.UniquenessCase.PartTwo.TwelveThirteen

namespace CFSG.PreuniquenessRankFour.Helpers
open CFSG.Open
open CFSG.Open
universe u
variable {G : Type u} [Group G] [Finite G]

public theorem pRank_bddAbove (p : ℕ) (hp : p.Prime) (H : Subgroup G) :
    BddAbove {rank | ∃ E : Subgroup G, E ≤ H ∧ IsElemAbelian p E ∧
      Nat.card E = p ^ rank} := by
  refine ⟨Nat.card G, ?_⟩
  rintro rank ⟨E, _, _, hcard⟩
  exact (Nat.lt_pow_self hp.one_lt).le.trans
    (hcard ▸ E.card_le_card_group)

end CFSG.PreuniquenessRankFour.Helpers

namespace CFSG.LocalAnalysis.RankFourTheoremC.PEmpty.L630
open CFSG.Open
open Subgroup
variable {G : Type} [Group G] [Finite G]

public theorem pRank_le_card {p : ℕ} (hp : 1 < p) (H : Subgroup G) :
    CFSG.Open.pRank p H ≤ Nat.card G := by
  unfold CFSG.Open.pRank
  refine csSup_le' ?_
  intro k hk
  obtain ⟨E, _, _, hk'⟩ := hk
  have h1 : Nat.card E ≤ Nat.card G := Subgroup.card_le_card_group E
  rw [hk'] at h1
  exact (Nat.lt_pow_self hp).le.trans h1

end CFSG.LocalAnalysis.RankFourTheoremC.PEmpty.L630

namespace CFSG.RankThree.GF2n.Smith81.S81Z
open CFSG
open CFSG.Open

public theorem isElemAbelian_of_sq {H : Type*} [Group H] (A : Subgroup H) (hsq : ∀ a ∈ A, a ^ 2 = 1) :
    IsElemAbelian 2 A := by
  refine ⟨⟨⟨fun a b => ?_⟩⟩, hsq⟩
  have h1 : (a : H) * a = 1 := by rw [← pow_two]; exact hsq a a.2
  have h2 : (b : H) * b = 1 := by rw [← pow_two]; exact hsq b b.2
  have h3 : (a : H) * b * ((a : H) * b) = 1 := by rw [← pow_two]; exact hsq _ (mul_mem a.2 b.2)
  apply Subtype.ext
  show (a : H) * b = b * a
  rw [eq_inv_of_mul_eq_one_left h3, mul_inv_rev, inv_eq_of_mul_eq_one_left h1,
    inv_eq_of_mul_eq_one_left h2]

end CFSG.RankThree.GF2n.Smith81.S81Z

namespace CFSG.StandardType.GGSFCore
open CFSG.Open
open scoped IsMulCommutative
variable {A : Type*} [Group A] {p : ℕ}

public theorem isElemAbelian_map_conj {E : Subgroup A} (hE : IsElemAbelian p E) (g : A) :
    IsElemAbelian p (E.map (MulAut.conj g).toMonoidHom) := by
  refine ⟨?_, fun x hx => ?_⟩
  · have := hE.1
    infer_instance
  · obtain ⟨y, hy, rfl⟩ := Subgroup.mem_map.mp hx
    rw [← map_pow, hE.2 y hy, map_one]

end CFSG.StandardType.GGSFCore

namespace CFSG.LinearGroups

public lemma isPGroup_of_isElemAbelian {p : ℕ} {X : Type*} [Group X]
    {E : Subgroup X} (hE : CFSG.Open.IsElemAbelian p E) : IsPGroup p E := by
  rw [isPGroup_iff_orderOf_dvd_pow]
  intro x
  exact ⟨1, by
    rw [pow_one, orderOf_dvd_iff_pow_eq_one]
    exact Subtype.ext (by simpa using hE.2 x.1 x.2)⟩

end CFSG.LinearGroups

namespace CFSG.LocalAnalysis.UniquenessCase.UC22.InS3.UC49
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem mem_pCoreOf_iff {L : Subgroup G} {x : G} (hx : x ∈ L) :
    x ∈ CFSG.Open.pCoreOf 2 L ↔ (⟨x, hx⟩ : L) ∈ CFSG.pCore 2 L := by
  constructor
  · rintro ⟨y, hy, hyx⟩
    have : y = ⟨x, hx⟩ := Subtype.ext hyx
    rwa [← this]
  · intro h
    exact ⟨⟨x, hx⟩, h, rfl⟩

end CFSG.LocalAnalysis.UniquenessCase.UC22.InS3.UC49

namespace CFSG.Quasithin.H.Om4
open Matrix
variable {K : Type} [Field K] [Finite K] [CharP K 2]

omit [Finite K] in
public theorem sl2_isSimple (h4 : 4 ≤ Nat.card K) : IsSimpleGroup (SpecialLinearGroup (Fin 2) K) := by
  have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
  have hc : Subgroup.center (SpecialLinearGroup (Fin 2) K) = ⊥ := by
    refine eq_bot_iff.mpr fun A hA => ?_
    obtain ⟨r, hr, hrA⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hA
    rw [Fintype.card_fin] at hr
    have h5 : (r - 1) ^ 2 = 0 := by linear_combination hr + (1 - r) * h2
    have hr1 : r = 1 := sub_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp h5)
    subst hr1
    rw [Subgroup.mem_bot]
    ext i j
    have := congrFun (congrFun hrA i) j
    simpa [Matrix.scalar_apply, Matrix.one_apply] using this.symm
  have : IsSimpleGroup (Matrix.ProjectiveSpecialLinearGroup (Fin 2) K) :=
    Matrix.ProjectiveSpecialLinearGroup.rank_two_simple h4
  have e : SpecialLinearGroup (Fin 2) K ≃* Matrix.ProjectiveSpecialLinearGroup (Fin 2) K :=
    QuotientGroup.quotientBot.symm.trans (QuotientGroup.quotientMulEquivOfEq hc.symm)
  exact e.isSimpleGroup

end CFSG.Quasithin.H.Om4

namespace CFSG.Quasithin.H13.LocDbl
open CFSG.Open
open CFSG.Quasithin
open CFSG.QuasithinUnique

public theorem isElemAbelian_map_mulEquiv {A A' : Type*} [Group A] [Group A'] (e : A ≃* A')
    {E : Subgroup A} (h : IsElemAbelian 2 E) : IsElemAbelian 2 (E.map e.toMonoidHom) := by
  refine ⟨⟨⟨fun x y => ?_⟩⟩, ?_⟩
  · obtain ⟨x', hx', hx⟩ := Subgroup.mem_map.1 x.2
    obtain ⟨y', hy', hy⟩ := Subgroup.mem_map.1 y.2
    apply Subtype.ext
    show x.1 * y.1 = y.1 * x.1
    rw [← hx, ← hy, ← map_mul, ← map_mul]
    exact congrArg e.toMonoidHom
      (congrArg Subtype.val (h.1.is_comm.comm (⟨x', hx'⟩ : E) ⟨y', hy'⟩))
  · intro x hx
    obtain ⟨x', hx', rfl⟩ := Subgroup.mem_map.1 hx
    rw [← map_pow, h.2 x' hx', map_one]

end CFSG.Quasithin.H13.LocDbl

namespace CFSG.LocalAnalysis.GLTheoremB.MovingAround.AltInputs
open CFSG.Open
open Subgroup

public theorem isElemAbelian_map {G H : Type} [Group G] [Group H] {p : ℕ} {E : Subgroup G}
    (f : G →* H) (_hf : Function.Injective f) (hE : IsElemAbelian p E) :
    IsElemAbelian p (E.map f) := by
  refine ⟨IsMulCommutative.of_comm ?_, ?_⟩
  · rintro a b
    obtain ⟨x, hx, hxa⟩ := Subgroup.mem_map.1 a.2
    obtain ⟨y, hy, hyb⟩ := Subgroup.mem_map.1 b.2
    apply Subtype.ext
    have hcomm : x * y = y * x := congrArg Subtype.val (hE.1.is_comm.comm ⟨x, hx⟩ ⟨y, hy⟩)
    show (a : H) * (b : H) = (b : H) * (a : H)
    rw [← hxa, ← hyb, ← map_mul, ← map_mul, hcomm]
  · rintro _ hx
    obtain ⟨x, hx', rfl⟩ := Subgroup.mem_map.1 hx
    rw [← map_pow, hE.2 x hx', map_one]

end CFSG.LocalAnalysis.GLTheoremB.MovingAround.AltInputs

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo.Small
open CFSG.Open
open Subgroup

public theorem isElemAbelian_map {X Y : Type} [Group X] [Group Y] {A : Subgroup X}
    (hA : IsElemAbelian 2 A) (f : X →* Y) : IsElemAbelian 2 (A.map f) := by
  refine ⟨⟨⟨fun x y => ?_⟩⟩, ?_⟩
  · obtain ⟨a, ha, hax⟩ := x.2
    obtain ⟨b, hb, hby⟩ := y.2
    apply Subtype.ext
    show (x : Y) * y = y * x
    rw [← hax, ← hby, ← map_mul, ← map_mul, ClassicalInvolution.Generic.DeltaClosure.comm_of_mem_elemAbelian hA ha hb]
  · rintro _ ⟨a, ha, rfl⟩
    rw [← map_pow, hA.2 a ha, map_one]

end CFSG.LocalAnalysis.UniquenessCase.PartTwo.Small

namespace CFSG.Quasithin.B2F
open CFSG.Open
universe u
variable {G : Type u} [Group G]

public theorem le_centralizer_self {V : Subgroup G} (hV : IsElemAbelian 2 V) :
    V ≤ Subgroup.centralizer (V : Set G) := fun x hx =>
  Subgroup.mem_centralizer_iff.mpr fun v hv => by
    have := hV.1
    exact setLike_mul_comm hv hx

end CFSG.Quasithin.B2F

namespace CFSG.OddStandard.SmallF3.Omega

public theorem _root_.CFSG.RankThree.PartTwo.Sec5.isElemAbelian_of_le {G : Type*} [Group G] {p : ℕ} {E E₀ : Subgroup G}
    (hE₀ : CFSG.Open.IsElemAbelian p E₀) (hEE₀ : E ≤ E₀) :
    CFSG.Open.IsElemAbelian p E := by
  have := hE₀.1
  refine ⟨⟨⟨fun a b => ?_⟩⟩, fun x hx => hE₀.2 x (hEE₀ hx)⟩
  have hc := congrArg Subtype.val (mul_comm' (⟨a, hEE₀ a.2⟩ : E₀) ⟨b, hEE₀ b.2⟩)
  exact Subtype.ext (by simpa using hc)

end CFSG.OddStandard.SmallF3.Omega

namespace CFSG.LocalAnalysis.RankThreeTheoremC.TenFourteenTwo
open Subgroup

public theorem eq_bot_of_perfect_of_le {X : Type*} [Group X] {J K₁ : Subgroup X} (hJK : J ≤ K₁)
    (hJp : ⁅J, J⁆ = J) (hs : Group.IsSolvable K₁) : J = ⊥ := by
  have := hs
  have : Group.IsSolvable J :=
    Group.isSolvable_of_isSolvable_injective (Subgroup.inclusion_injective hJK)
  have : Group.IsPerfect J :=
    (isPerfect_iff_commutator_eq J).mpr hJp
  obtain ⟨n, hn⟩ := (inferInstance : Group.IsSolvable J).solvable
  have htop : ∀ k, Subgroup.derivedSeries J k = ⊤ := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Subgroup.derivedSeries_succ, ih]
      exact (inferInstance : Group.IsPerfect J).commutator_eq_top
  rw [htop n] at hn
  rw [eq_bot_iff]
  intro x hx
  have : (⟨x, hx⟩ : J) ∈ (⊥ : Subgroup J) := hn ▸ mem_top _
  exact (mem_bot.mpr (congrArg Subtype.val (mem_bot.mp this)))

end CFSG.LocalAnalysis.RankThreeTheoremC.TenFourteenTwo

namespace CFSG.OddStandard.SmallF3.HarrisU33.S4B
open Subgroup
variable {G : Type} [Group G] [Finite G] {t : G}

omit [Finite G] in
public lemma isElemAbelian_inf_centralizer {A : Subgroup G}
    (hA : CFSG.Open.IsElemAbelian 2 A) :
    CFSG.Open.IsElemAbelian 2 (A ⊓ centralizer ({t} : Set G)) := by
  refine ⟨IsMulCommutative.of_comm fun x y => Subtype.ext ?_,
    fun x hx => hA.2 x (Subgroup.mem_inf.mp hx).1⟩
  have : IsMulCommutative ↥A := hA.1
  exact congrArg (Subtype.val : ↥A → G) (mul_comm'
    (⟨(x : G), (Subgroup.mem_inf.mp x.2).1⟩ : ↥A)
    (⟨(y : G), (Subgroup.mem_inf.mp y.2).1⟩ : ↥A))

end CFSG.OddStandard.SmallF3.HarrisU33.S4B

namespace CFSG.RankThree.PartTwo.Sec19.SimsC198
open CFSG
variable {S : Type} [Group S] [Finite S]

omit [Finite S] in
public theorem isElemAbelian_of_le {E F : Subgroup S} (hEF : E ≤ F)
    (hF : CFSG.Open.IsElemAbelian 3 F) : CFSG.Open.IsElemAbelian 3 E := by
  have hFF : ∀ x ∈ F, ∀ y ∈ F, x * y = y * x := fun x hx y hy =>
    congrArg Subtype.val (isMulCommutative_iff.mp hF.1 ⟨x, hx⟩ ⟨y, hy⟩)
  exact ⟨isMulCommutative_iff.mpr fun a b => Subtype.ext (hFF a (hEF a.2) b (hEF b.2)),
    fun x hx => hF.2 x (hEF hx)⟩

end CFSG.RankThree.PartTwo.Sec19.SimsC198

namespace CFSG.LocalAnalysis.RankThreeTheoremC
open CFSG.Open
open Subgroup
open scoped MatrixGroups commutatorElement

public theorem isElemAbelian_map_subtype {J : Type} [Group J] (D : Subgroup J) (q : ℕ)
    (E : Subgroup D) (hcomm : ∀ x ∈ E, ∀ y ∈ E, x * y = y * x) (hexp : ∀ d : D, d ^ q = 1) :
    IsElemAbelian q (E.map D.subtype) := by
  refine ⟨⟨⟨fun a b => ?_⟩⟩, ?_⟩
  · obtain ⟨a, ha⟩ := a
    obtain ⟨b, hb⟩ := b
    obtain ⟨x, hx, rfl⟩ := ha
    obtain ⟨y, hy, rfl⟩ := hb
    apply Subtype.ext
    change (x : J) * y = y * x
    exact congrArg Subtype.val (hcomm x hx y hy)
  · rintro _ ⟨x, -, rfl⟩
    rw [Subgroup.subtype_apply, ← Subgroup.coe_pow, hexp x, Subgroup.coe_one]

end CFSG.LocalAnalysis.RankThreeTheoremC

namespace CFSG.ComponentClassification.AS81.SZ
open Subgroup
open CFSG.Open
variable {G : Type} [Group G]

public theorem le_centralizer_of_elemAbelian {Z : Subgroup G} (hZ : IsElemAbelian 2 Z) :
    Z ≤ centralizer (Z : Set G) := fun z hz => mem_centralizer_iff.mpr fun w hw =>
  congrArg Subtype.val (hZ.1.is_comm.comm ⟨w, hw⟩ ⟨z, hz⟩)

end CFSG.ComponentClassification.AS81.SZ

namespace CFSG.Quasithin.He15
open CFSG.Open
open scoped Pointwise commutatorElement
variable {G : Type} [Group G]

public theorem isElemAbelian_zpowers {x : G} {p : ℕ} (hx : x ^ p = 1) :
    IsElemAbelian p (Subgroup.zpowers x) := isElemAbelian_zpowers_of_pow_eq_one hx

end CFSG.Quasithin.He15

namespace CFSG.LocalAnalysis.RankThreeUC
open CFSG.Open
open Subgroup

public theorem _root_.CFSG.LocalAnalysis.RankFourTheoremC.exists_card_eq_pow_of_isElemAbelian {X : Type*} [Group X] [Finite X] {p : ℕ} [Fact p.Prime]
    {A : Subgroup X} (hA : IsElemAbelian p A) : ∃ k, Nat.card A = p ^ k :=
  (show IsPGroup p A from
    fun x => ⟨1, by rw [pow_one]; exact Subtype.ext (hA.2 x x.2)⟩).exists_card_eq

end CFSG.LocalAnalysis.RankThreeUC

namespace CFSG.LocalAnalysis.GLTheoremB.MovingAround.Lemma1112b
open CFSG.Open

public theorem isElemAbelian_map {p : ℕ} {H G' : Type*} [Group H] [Group G'] {E : Subgroup H}
    (hE : IsElemAbelian p E) (f : H →* G') : IsElemAbelian p (E.map f) := by
  have hcomm : ∀ x ∈ E.map f, ∀ y ∈ E.map f, x * y = y * x := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [← map_mul, ← map_mul]
    congr 1
    exact congrArg Subtype.val (hE.1.is_comm.comm ⟨x, hx⟩ ⟨y, hy⟩)
  refine ⟨⟨⟨fun x y => Subtype.ext (hcomm x.1 x.2 y.1 y.2)⟩⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  rw [← map_pow, hE.2 x hx, map_one]

end CFSG.LocalAnalysis.GLTheoremB.MovingAround.Lemma1112b

namespace CFSG.LocalAnalysis.GLTheoremA.S8.CoRows
open CFSG.Open

public theorem isElemAbelian_map_equiv {Q R : Type*} [Group Q] [Group R] {p : ℕ} (ψ : Q ≃* R)
    {E : Subgroup Q} (hE : IsElemAbelian p E) : IsElemAbelian p (E.map ψ.toMonoidHom) := by
  refine ⟨⟨⟨fun a b => ?_⟩⟩, ?_⟩
  · obtain ⟨_, ⟨a', ha', rfl⟩⟩ := a
    obtain ⟨_, ⟨b', hb', rfl⟩⟩ := b
    apply Subtype.ext
    simp only [Subgroup.coe_mul]
    rw [← map_mul, ← map_mul]
    exact congrArg _ (congrArg Subtype.val (hE.1.is_comm.comm ⟨a', ha'⟩ ⟨b', hb'⟩))
  · rintro _ ⟨a', ha', rfl⟩
    rw [← map_pow, hE.2 a' ha', map_one]

end CFSG.LocalAnalysis.GLTheoremA.S8.CoRows

namespace CFSG.LocalAnalysis.UniquenessCase.UCK
open CFSG.Open
open Subgroup
open scoped Pointwise
variable {G : Type*} [Group G]

public theorem isElemAbelian_zpowers {p : ℕ} {u : G} (hu : orderOf u = p) :
    CFSG.Open.IsElemAbelian p (zpowers u) := by
  refine ⟨⟨⟨fun a b => Subtype.ext ?_⟩⟩, fun x hx => ?_⟩
  · obtain ⟨i, hi⟩ := mem_zpowers_iff.1 a.2
    obtain ⟨j, hj⟩ := mem_zpowers_iff.1 b.2
    change (a : G) * b = b * a
    rw [← hi, ← hj]
    exact (Commute.zpow_zpow_self u i j).eq
  · obtain ⟨k, rfl⟩ := mem_zpowers_iff.1 hx
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ← hu, pow_orderOf_eq_one,
      one_zpow]

end CFSG.LocalAnalysis.UniquenessCase.UCK

namespace CFSG.QuasithinUnique.Setup.Campbell
open Subgroup
open CFSG.Quasithin
variable {G : Type*} [Group G]

public theorem isElemAbelian_zpowers {x : G} (hx : x ^ 2 = 1) :
    CFSG.Open.IsElemAbelian 2 (Subgroup.zpowers x) := Quasithin.isElemAbelian_zpowers_of_pow_eq_one hx

end CFSG.QuasithinUnique.Setup.Campbell

namespace CFSG.ComponentClassification.UnbalancedGS
open Subgroup
open scoped commutatorElement

public theorem index_ne_two_of_perfect {G : Type*} [Group G] (hG : Group.IsPerfect G)
    (H : Subgroup G) : H.index ≠ 2 := by
  intro h2
  have : H.Normal := normal_of_index_eq_two h2
  have hcomm : ∀ a b : G ⧸ H, a * b = b * a := by
    have hcard : Nat.card (G ⧸ H) = 2 := by rw [← index_eq_card, h2]
    have : IsCyclic (G ⧸ H) := isCyclic_of_prime_card (p := 2) hcard
    exact isMulCommutative_iff.mp inferInstance
  have hle : commutator G ≤ H := by
    rw [_root_.commutator_def, commutator_le]
    intro a _ b _
    rw [← QuotientGroup.eq_one_iff, ← QuotientGroup.mk'_apply, map_commutatorElement,
      commutatorElement_eq_one_iff_mul_comm]
    exact hcomm _ _
  rw [Group.isPerfect_def.mp hG, top_le_iff] at hle
  rw [hle, index_top] at h2
  exact absurd h2 (by norm_num)

end CFSG.ComponentClassification.UnbalancedGS

namespace CFSG.AGLEmbedding.KFactProofs.Sp48
open CFSG.Open

public theorem isElemAbelian_comap_of_inj {G H : Type*} [Group G] [Group H] {f : G →* H}
    (hf : Function.Injective f) {E : Subgroup H} {p : ℕ} (hE : IsElemAbelian p E) :
    IsElemAbelian p (E.comap f) := by
  refine ⟨IsMulCommutative.of_comm ?_, fun x hx => ?_⟩
  · rintro ⟨a, ha⟩ ⟨b, hb⟩
    apply Subtype.ext
    apply hf
    have := hE.1.is_comm.comm ⟨f a, ha⟩ ⟨f b, hb⟩
    simpa using congrArg Subtype.val this
  · apply hf
    rw [map_pow, hE.2 _ hx, map_one]

end CFSG.AGLEmbedding.KFactProofs.Sp48

namespace CFSG.LocalAnalysis.GLTheoremA.T123CB
open CFSG.Open
variable {T : Type} {T' : Type} [Group T] [Group T']

public theorem isElemAbelian_map {p : ℕ} (e : T ≃* T') {A : Subgroup T}
    (hA : IsElemAbelian p A) : IsElemAbelian p (A.map e.toMonoidHom) := by
  have : IsMulCommutative ↥A := hA.1
  refine ⟨inferInstance, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  rw [MulEquiv.coe_toMonoidHom, ← map_pow, hA.2 x hx, map_one]

end CFSG.LocalAnalysis.GLTheoremA.T123CB

namespace CFSG.EvenSporadicStandard.HSStd.HFI
open Subgroup
variable {G : Type*} [Group G]

public theorem isElemAbelian_closure {s : Set G} (hc : s.Pairwise Commute) (h2 : ∀ x ∈ s, x * x = 1) :
    CFSG.Open.IsElemAbelian 2 (closure s) := by
  have : IsMulCommutative (closure s) := isMulCommutative_closure hc
  refine ⟨inferInstance, fun g hg => ?_⟩
  induction hg using Subgroup.closure_induction with
  | mem x hx => rw [pow_two]; exact h2 x hx
  | one => exact one_pow 2
  | mul x y hx hy hx2 hy2 =>
    have hxy : Commute x y :=
      congrArg Subtype.val (IsMulCommutative.is_comm.comm (⟨x, hx⟩ : closure s) ⟨y, hy⟩)
    rw [hxy.mul_pow, hx2, hy2, one_mul]
  | inv x hx hx2 => rw [inv_pow, hx2, inv_one]

end CFSG.EvenSporadicStandard.HSStd.HFI

namespace CFSG.LocalAnalysis.RankFourTheoremC.PPointP

public theorem conj_ne_one {G : Type} [Group G] {y : G} (hy1 : y ≠ 1) (m : G) : m * y * m⁻¹ ≠ 1 := by
  intro h0
  exact hy1 ((MulEquiv.map_eq_one_iff (MulAut.conj m)).mp h0)

end CFSG.LocalAnalysis.RankFourTheoremC.PPointP

namespace CFSG.LocalAnalysis.GLTheoremA.H248

public theorem isElemAbelian_map {H K : Type} [Group H] [Group K] (f : H →* K) (_hf : Function.Injective f)
    {p : ℕ} {E : Subgroup H} (hE : CFSG.Open.IsElemAbelian p E) :
    CFSG.Open.IsElemAbelian p (E.map f) := by
  obtain ⟨hcomm, hexp⟩ := hE
  refine ⟨⟨⟨fun a b => ?_⟩⟩, ?_⟩
  · obtain ⟨x, hx, hxa⟩ := Subgroup.mem_map.mp a.2
    obtain ⟨y, hy, hyb⟩ := Subgroup.mem_map.mp b.2
    have hxy : x * y = y * x := by
      simpa using congrArg Subtype.val (hcomm.is_comm.comm (⟨x, hx⟩ : E) ⟨y, hy⟩)
    apply Subtype.ext
    simp only [Subgroup.coe_mul]
    rw [← hxa, ← hyb, ← map_mul, ← map_mul, hxy]
  · rintro _ ⟨x, hx, rfl⟩
    rw [← map_pow, hexp x hx, map_one]

end CFSG.LocalAnalysis.GLTheoremA.H248

namespace CFSG.HardMathSupport.Solomon.Coordinator.ChevQ.Bal209TwoAux
open CFSG.Open
variable {G : Type} [Group G] [Finite G]

public theorem pRank_le_card (p : ℕ) [Fact p.Prime] (H : Subgroup G) :
    CFSG.Open.pRank p H ≤ Nat.card G := by
  unfold CFSG.Open.pRank
  apply csSup_le'
  rintro k ⟨F, -, -, hF⟩
  have h1 : Nat.card F ≤ Nat.card G := Subgroup.card_le_card_group F
  have h2 : k < p ^ k := Nat.lt_pow_self (Fact.out : p.Prime).one_lt
  calc k ≤ p ^ k := h2.le
    _ = Nat.card F := hF.symm
    _ ≤ Nat.card G := h1

end CFSG.HardMathSupport.Solomon.Coordinator.ChevQ.Bal209TwoAux

namespace CFSG.ShultStronglyClosedTI.PairInvolutionFixedField
variable {G : Type*} [Group G]

public theorem conj_ne_one {a w : G} (ha : a ≠ 1) : w⁻¹ * a * w ≠ 1 := by
  intro h
  apply ha
  have h' := congrArg (fun x : G => w * x * w⁻¹) h
  simpa only [mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one] using h'

end CFSG.ShultStronglyClosedTI.PairInvolutionFixedField

namespace CFSG.ComponentClassification.Sol76.Sig.GSYard02

public lemma elemAbelian_closure {G : Type*} [Group G] (S : Set G)
    (hc : ∀ x ∈ S, ∀ y ∈ S, x * y = y * x) (hs : ∀ x ∈ S, x ^ 2 = 1) :
    CFSG.Open.IsElemAbelian 2 (Subgroup.closure S) := by
  have hS : S ⊆ (Subgroup.centralizer S : Set G) := fun s hs' =>
    Subgroup.mem_centralizer_iff.mpr (fun t ht => hc t ht s hs')
  have hcl : Subgroup.closure S ≤ Subgroup.centralizer S := (Subgroup.closure_le _).mpr hS
  have hcomm : ∀ x ∈ Subgroup.closure S, ∀ y ∈ Subgroup.closure S, x * y = y * x := by
    intro x hx y hy
    have hxx := Subgroup.closure_le_centralizer_centralizer S hx
    exact (Subgroup.mem_centralizer_iff.mp hxx y (hcl hy)).symm
  have hsq : ∀ x ∈ Subgroup.closure S, x ^ 2 = 1 := by
    intro x hx
    induction hx using Subgroup.closure_induction with
    | mem x hx => exact hs x hx
    | one => simp
    | mul x y hx hy ihx ihy =>
      rw [(show Commute x y from hcomm x hx y hy).mul_pow 2, ihx, ihy, one_mul]
    | inv x hx ih => rw [inv_pow, ih, inv_one]
  exact ⟨⟨⟨fun a b => Subtype.ext (hcomm a a.2 b b.2)⟩⟩, fun x hx => hsq x hx⟩

end CFSG.ComponentClassification.Sol76.Sig.GSYard02

namespace CFSG.Quasithin.H13
open CFSG.Open
open scoped Pointwise
variable {Y : Type*} {Z : Type*} [Group Y] [Group Z] (ψ : Y ≃* Z)

public theorem _root_.CFSG.Quasithin.isTwoLocal_map {M : Subgroup Y} (h : IsTwoLocal M) : IsTwoLocal (M.map ψ.toMonoidHom) := by
  obtain ⟨R, hR, hR2, rfl⟩ := h
  refine ⟨R.map ψ.toMonoidHom, fun h => hR ?_, hR2.map ψ.toMonoidHom,
    Subgroup.map_equiv_normalizer_eq R ψ⟩
  exact (Subgroup.map_eq_bot_iff_of_injective _ ψ.injective).mp h

end CFSG.Quasithin.H13

namespace CFSG.LocalAnalysis.RankThreeTheoremC.WeakClosureHeis.G2Radical
open scoped commutatorElement
variable {G : Type*} [Group G]

public theorem class_two_pow_prime {p : ℕ} (hp : p.Prime) (hp3 : 2 < p) (x y : G)
    (hx : Commute ⁅y, x⁆ x) (hy : Commute ⁅y, x⁆ y) (hc : ⁅y, x⁆ ^ p = 1) :
    (x * y) ^ p = x ^ p * y ^ p := by
  rw [WeakClosureThree.class_two_pow x y hx hy p]
  obtain ⟨k, hk⟩ := hp.dvd_choose_self (by norm_num : 2 ≠ 0) hp3
  rw [hk, pow_mul, hc, one_pow, one_mul]

end CFSG.LocalAnalysis.RankThreeTheoremC.WeakClosureHeis.G2Radical

namespace CFSG.OddStandard.SmallF3.Omega
open Subgroup

public theorem local_four_le_card_inf_cent_of_card_sixteen {G : Type} [Group G] [Finite G]
    {E : Subgroup G} (hE : CFSG.Open.IsElemAbelian 2 E) (hcard : Nat.card E = 16) {v : G}
    (hnorm : ∀ e ∈ E, v * e * v⁻¹ ∈ E) (hv2 : v * v = 1) :
    4 ≤ Nat.card ↥(E ⊓ centralizer ({v} : Set G)) := by
  have h := local_card_le_sq_inf_cent hE hnorm hv2
  rw [hcard] at h
  by_contra hlt
  have h3 : Nat.card ↥(E ⊓ centralizer ({v} : Set G)) ≤ 3 := by omega
  have h9 := Nat.mul_le_mul h3 h3
  omega

end CFSG.OddStandard.SmallF3.Omega

namespace CFSG.LocalAnalysis.EvenBN.G2
open Subgroup
open CFSG.Open
open scoped commutatorElement Pointwise

public theorem isElemAbelian_range {G M : Type*} [Group G] [Group M] {E : Subgroup G}
    (hE : IsElemAbelian 2 E) (ψ : E →* M) : IsElemAbelian 2 ψ.range := by
  have := hE.1
  refine ⟨⟨⟨fun a b => ?_⟩⟩, fun y hy => ?_⟩
  · obtain ⟨x, hx⟩ := a.2
    obtain ⟨z, hz⟩ := b.2
    refine Subtype.ext ?_
    change (a : M) * b = b * a
    rw [← hx, ← hz, ← map_mul, ← map_mul, mul_comm' x z]
  · obtain ⟨x, rfl⟩ := hy
    rw [← map_pow]
    have : x ^ 2 = 1 := Subtype.ext (by rw [Subgroup.coe_pow, Subgroup.coe_one]; exact hE.2 _ x.2)
    rw [this, map_one]

end CFSG.LocalAnalysis.EvenBN.G2

namespace CFSG.LocalAnalysis.GLTheoremA.H301B
open CFSG.Open

public theorem isElemAbelian_comap_of_inj {G H : Type*} [Group G] [Group H] {p : ℕ}
    {B : Subgroup H} (hB : IsElemAbelian p B) {f : G →* H} (hf : Function.Injective f) :
    IsElemAbelian p (B.comap f) := by
  have := hB.1
  refine ⟨⟨⟨fun a b => Subtype.ext (hf ?_)⟩⟩,
    fun x hx => hf (by rw [map_pow, hB.2 _ hx, map_one])⟩
  have hc := congrArg Subtype.val (mul_comm' (⟨f a, a.2⟩ : B) ⟨f b, b.2⟩)
  simpa using hc

end CFSG.LocalAnalysis.GLTheoremA.H301B

namespace CFSG.LocalAnalysis.WeakClosure81
open CFSG.Open
open Subgroup
open scoped Pointwise commutatorElement

public theorem isElemAbelian_of_card_two {H : Type*} [Group H] {B : Subgroup H}
    (hB : Nat.card B = 2) : IsElemAbelian 2 B := by
  have hsq : ∀ x ∈ B, x ^ 2 = 1 := by
    intro x hx
    have hd : orderOf (⟨x, hx⟩ : ↥B) ∣ 2 := by
      have h0 := orderOf_dvd_natCard (⟨x, hx⟩ : ↥B)
      rwa [hB] at h0
    simpa using congrArg Subtype.val (orderOf_dvd_iff_pow_eq_one.1 hd)
  refine ⟨⟨⟨fun a b => ?_⟩⟩, hsq⟩
  apply Subtype.ext
  have ha := hsq a a.2
  have hb := hsq b b.2
  have hab := hsq (a * b) (B.mul_mem a.2 b.2)
  rw [pow_two] at ha hb hab
  have h1 : ((a : H) * b)⁻¹ = (a : H) * b := inv_eq_of_mul_eq_one_right hab
  rw [mul_inv_rev, inv_eq_of_mul_eq_one_right ha, inv_eq_of_mul_eq_one_right hb] at h1
  exact h1.symm

end CFSG.LocalAnalysis.WeakClosure81

namespace CFSG.LocalAnalysis.RankThreeUC.S15.K63ThreeProof

public theorem isPerfect_of_simple {S : Type*} [Group S] (hs : IsSimpleGroup S)
    (hna : ¬ IsMulCommutative S) : Group.IsPerfect S := by
  refine ⟨?_⟩
  rcases hs.eq_bot_or_eq_top_of_normal (commutator S) with h | h
  · exact absurd ((commutator_eq_bot_iff S).mp h) hna
  · exact h

end CFSG.LocalAnalysis.RankThreeUC.S15.K63ThreeProof

namespace CFSG.OddStandard.SmallF3.Omega

public theorem isElemAbelian_map_conj {G : Type} [Group G] {E : Subgroup G} (u : G)
    (hE : CFSG.Open.IsElemAbelian 2 E) :
    CFSG.Open.IsElemAbelian 2 (E.map (MulAut.conj u).toMonoidHom) := by
  have : IsMulCommutative E := hE.1
  refine ⟨inferInstance, ?_⟩
  rintro x hx
  obtain ⟨e, he, rfl⟩ := hx
  rw [← map_pow, hE.2 e he, map_one]

end CFSG.OddStandard.SmallF3.Omega

namespace CFSG.Quasithin
open CFSG.Open
open scoped commutatorElement
variable {X : Type} [Group X] [Finite X]

omit [Finite X] in
public theorem _root_.CFSG.Walter.isElemAbelian_sup {A B : Subgroup X} {p : ℕ} (hA : IsElemAbelian p A)
    (hB : IsElemAbelian p B) (hAB : A ≤ Subgroup.centralizer (B : Set X)) :
    IsElemAbelian p (A ⊔ B) := by
  have hAA : A ≤ Subgroup.centralizer (A : Set X) := by
    intro x hx
    rw [Subgroup.mem_centralizer_iff]
    intro y hy
    exact congrArg Subtype.val (hA.1.is_comm.comm ⟨y, hy⟩ ⟨x, hx⟩)
  have hBB : B ≤ Subgroup.centralizer (B : Set X) := by
    intro x hx
    rw [Subgroup.mem_centralizer_iff]
    intro y hy
    exact congrArg Subtype.val (hB.1.is_comm.comm ⟨y, hy⟩ ⟨x, hx⟩)
  have hC : A ⊔ B ≤ Subgroup.centralizer ((A ⊔ B : Subgroup X) : Set X) := by
    refine sup_le ?_ ?_
    · rw [Subgroup.le_centralizer_iff]
      exact sup_le hAA (Subgroup.le_centralizer_iff.mp hAB)
    · rw [Subgroup.le_centralizer_iff]
      exact sup_le hAB hBB
  refine ⟨⟨⟨fun a b => Subtype.ext ((Subgroup.mem_centralizer_iff.mp (hC b.2)) a a.2)⟩⟩, ?_⟩
  intro x hx
  have hx' : x ∈ ((A ⊔ B : Subgroup X) : Set X) := hx
  rw [Subgroup.coe_mul_of_left_le_normalizer_right A B
    (hAB.trans (Subgroup.centralizer_le_normalizer _))] at hx'
  obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_mul.mp hx'
  have hcomm : Commute a b := ((Subgroup.mem_centralizer_iff.mp (hAB ha)) b hb).symm
  rw [hcomm.mul_pow, hA.2 a ha, hB.2 b hb, one_mul]

end CFSG.Quasithin

namespace CFSG.LocalAnalysis.GLTheoremA.S267.ModelGen
open CFSG.Open
variable {p : ℕ}

public theorem isElemAbelian_range {G G' : Type*} [Group G] [Group G'] {B : Subgroup G}
    (hB : IsElemAbelian p B) (f : ↥B →* G') : IsElemAbelian p f.range := by
  refine ⟨⟨⟨fun a b => ?_⟩⟩, ?_⟩
  · obtain ⟨_, x, rfl⟩ := a
    obtain ⟨_, y, rfl⟩ := b
    apply Subtype.ext
    show f x * f y = f y * f x
    rw [← map_mul, ← map_mul, hB.1.is_comm.comm x y]
  · rintro _ ⟨x, rfl⟩
    rw [← map_pow, show x ^ p = 1 from Subtype.ext (hB.2 x x.2), map_one]

end CFSG.LocalAnalysis.GLTheoremA.S267.ModelGen

namespace CFSG.Quasithin.MS93.S512G

public theorem isElemAbelian_two_of_le {Γ : Type*} [Group Γ] {E E' : Subgroup Γ} (hEE' : E ≤ E')
    (hE' : CFSG.Open.IsElemAbelian 2 E') : CFSG.Open.IsElemAbelian 2 E := by
  refine ⟨IsMulCommutative.of_comm fun x y => ?_, fun x hx => hE'.2 x (hEE' hx)⟩
  apply Subtype.ext
  have hxy := congrArg Subtype.val ((isMulCommutative_iff.mp hE'.1) ⟨x, hEE' x.2⟩ ⟨y, hEE' y.2⟩)
  exact hxy

end CFSG.Quasithin.MS93.S512G

namespace CFSG.QuasithinUnique.Unc25K1
open Matrix
open scoped MatrixGroups
variable {F : Type*} [Field F]

public theorem mul_self_fin_two (A : Matrix (Fin 2) (Fin 2) F) :
    A * A = A.trace • A - A.det • (1 : Matrix (Fin 2) (Fin 2) F) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.det_fin_two] <;> ring

end CFSG.QuasithinUnique.Unc25K1

namespace CFSG.Quasithin.H13
open CFSG.Open

public theorem _root_.CFSG.QuasithinUnique.Id2519.isElemAbelian_map_hom {X Y : Type} [Group X] [Group Y] (p : ℕ) (f : X →* Y) {E : Subgroup X}
    (hE : IsElemAbelian p E) : IsElemAbelian p (E.map f) := by
  refine ⟨⟨⟨fun a b => Subtype.ext ?_⟩⟩, ?_⟩
  · obtain ⟨x, hx, hxa⟩ := Subgroup.mem_map.mp a.2
    obtain ⟨y, hy, hyb⟩ := Subgroup.mem_map.mp b.2
    have hxy : x * y = y * x := congrArg Subtype.val (isMulCommutative_iff.mp hE.1 ⟨x, hx⟩ ⟨y, hy⟩)
    show (a : Y) * (b : Y) = (b : Y) * (a : Y)
    rw [← hxa, ← hyb, ← map_mul, ← map_mul, hxy]
  · intro z hz
    obtain ⟨x, hx, hxz⟩ := Subgroup.mem_map.mp hz
    rw [← hxz, ← map_pow, hE.2 x hx, map_one]

end CFSG.Quasithin.H13

namespace CFSG.LocalAnalysis.GLTheoremA.KD264Gen
open CFSG.Open
variable {Y : Type} [Group Y] [Finite Y]

omit [Finite Y] in
public theorem isElemAbelian_map {p : ℕ} {A : Type*} [Group A] {f : A →* Y} (_hf : Function.Injective f)
    {S : Subgroup A} (hS : IsElemAbelian p S) : IsElemAbelian p (S.map f) := by
  have hcomm : ∀ u ∈ S.map f, ∀ v ∈ S.map f, u * v = v * u := by
    intro u hu v hv
    obtain ⟨s, hs, rfl⟩ := Subgroup.mem_map.1 hu
    obtain ⟨t, ht, rfl⟩ := Subgroup.mem_map.1 hv
    have hst : s * t = t * s := by
      have := hS.1.is_comm.comm (⟨s, hs⟩ : S) ⟨t, ht⟩
      exact congrArg Subtype.val this
    rw [← map_mul, ← map_mul, hst]
  refine ⟨⟨⟨fun x y => Subtype.ext (hcomm x x.2 y y.2)⟩⟩, ?_⟩
  intro x hx
  obtain ⟨s, hs, hsx⟩ := Subgroup.mem_map.1 hx
  rw [← hsx, ← map_pow, hS.2 s hs, map_one]

end CFSG.LocalAnalysis.GLTheoremA.KD264Gen

namespace CFSG.ComponentClassification.Asc75Lemma31
open Subgroup
open CFSG.Open
open scoped Pointwise commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem le_normalizer_of_le {p : ℕ} {V A B : Subgroup G} (hV : IsElemAbelian p V) (hA : A ≤ V)
    (hB : B ≤ V) : B ≤ normalizer (A : Set G) := by
  intro b hb
  have hbV := hB hb
  have hcomm : ∀ a ∈ V, b * a * b⁻¹ = a := fun a ha => by
    have hc : b * a = a * b := congrArg Subtype.val (hV.1.is_comm.comm ⟨b, hbV⟩ ⟨a, ha⟩)
    rw [hc, mul_assoc, mul_inv_cancel, mul_one]
  rw [mem_normalizer_iff]
  intro a
  constructor
  · intro ha
    rw [hcomm a (hA ha)]
    exact ha
  · intro ha
    have haV : a ∈ V := by
      have h1 := mul_mem (mul_mem (inv_mem hbV) (hA ha)) hbV
      simpa [mul_assoc] using h1
    rwa [hcomm a haV] at ha

end CFSG.ComponentClassification.Asc75Lemma31

namespace CFSG.Sporadic.Th.Max3.Rank

public theorem isElemAbelian_closure {G : Type*} [Group G] {S : Set G}
    (hS : ∀ a ∈ S, ∀ b ∈ S, a * b = b * a) (hS2 : ∀ a ∈ S, a ^ 2 = 1) :
    CFSG.Open.IsElemAbelian 2 (Subgroup.closure S) := by
  have hcomm : IsMulCommutative (Subgroup.closure S) :=
    Subgroup.isMulCommutative_closure fun a ha b hb _ => hS a ha b hb
  refine ⟨hcomm, fun a ha => ?_⟩
  induction ha using Subgroup.closure_induction with
  | mem a ha => exact hS2 a ha
  | one => exact one_pow 2
  | mul a b ha hb iha ihb =>
    rw [(show Commute a b from setLike_mul_comm ha hb).mul_pow, iha, ihb, one_mul]
  | inv a ha iha => rw [inv_pow, iha, inv_one]

end CFSG.Sporadic.Th.Max3.Rank

namespace CFSG.ComponentClassification.AS76b
open Subgroup
open CFSG.Open
variable {G : Type} [Group G]

public theorem le_centralizer_self_of_isElemAbelian {p : ℕ} {E : Subgroup G} (hE : IsElemAbelian p E) :
    E ≤ centralizer (E : Set G) := by
  intro a ha
  rw [mem_centralizer_iff]
  intro b hb
  exact congrArg Subtype.val (hE.1.is_comm.comm ⟨b, hb⟩ ⟨a, ha⟩)

end CFSG.ComponentClassification.AS76b

namespace CFSG.SectionRank.QTK

public theorem isElemAbelian_zpowers {G : Type*} [Group G] {x : G} {r : ℕ} (hx : x ^ r = 1) :
    CFSG.Open.IsElemAbelian r (Subgroup.zpowers x) := Quasithin.isElemAbelian_zpowers_of_pow_eq_one hx

end CFSG.SectionRank.QTK

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Open
open Subgroup
open scoped commutatorElement Pointwise
variable {G : Type} [Group G] [Finite G]

public theorem _root_.CFSG.HardMathSupport.Solomon.UniquenessMaximal.isPGroup_of_isElemAbelian {p : ℕ} {A : Subgroup G} (hA : IsElemAbelian p A) :
    IsPGroup p ↥A := by
  rw [isPGroup_iff_exists_orderOf_dvd_pow]
  refine ⟨1, fun x => ?_⟩
  rw [pow_one, orderOf_dvd_iff_pow_eq_one]
  exact Subtype.ext (by simpa using hA.2 (x : G) x.2)

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.Quasithin.H13.I1277
open CFSG.Open

public theorem isElemAbelian_two_of_sq {H : Type} [Group H] (E : Subgroup H)
    (h : ∀ x ∈ E, x ^ 2 = 1) : IsElemAbelian 2 E := by
  have hinv : ∀ x ∈ E, x⁻¹ = x := fun x hx =>
    inv_eq_of_mul_eq_one_right (by rw [← pow_two]; exact h x hx)
  refine ⟨⟨⟨fun a b => Subtype.ext ?_⟩⟩, h⟩
  have hab : ((a : H) * (b : H))⁻¹ = (a : H) * (b : H) :=
    inv_eq_of_mul_eq_one_right (by rw [← pow_two]; exact h _ (E.mul_mem a.2 b.2))
  rw [mul_inv_rev, hinv _ a.2, hinv _ b.2] at hab
  exact hab.symm

end CFSG.Quasithin.H13.I1277

namespace CFSG.CGT.PushingUpLit.A78L3.L3Side
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.Quasithin.H.SL3Pair.eq_one_of_pow_two_pow {K : Type} [Field K] [CharP K 2] {lam : K} {k : ℕ}
    (h1 : lam ^ 2 ^ k = 1) : lam = 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h2 : (lam - 1) ^ 2 ^ k = 0 := by rw [sub_pow_char_pow, h1, one_pow, sub_self]
  exact sub_eq_zero.1 ((pow_eq_zero_iff (by positivity)).1 h2)

end CFSG.CGT.PushingUpLit.A78L3.L3Side

namespace CFSG.Quasithin.S15223P4.B
open CFSG.Open
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem relIndex_pCoreOf_eq_card_quot (X : Subgroup G) :
    (pCoreOf 2 X).relIndex X = Nat.card (↥X ⧸ CFSG.pCore 2 ↥X) := by
  unfold Subgroup.relIndex pCoreOf
  rw [Subgroup.subgroupOf, Subgroup.comap_map_eq_self_of_injective X.subtype_injective,
    Subgroup.index_eq_card]

end CFSG.Quasithin.S15223P4.B

namespace CFSG.GH74.QTGen4.Recog.G23.P7.HFactsAux
open CFSG.Open
variable {X : Type} {G : Type} [Group X] [Group G]

public theorem isElemAbelian_map (ι : X →* G) {p : ℕ} {E : Subgroup X} (h : IsElemAbelian p E) :
    IsElemAbelian p (E.map ι) := by
  obtain ⟨hc, hp⟩ := h
  refine ⟨⟨⟨fun u v => ?_⟩⟩, fun z hz => ?_⟩
  · obtain ⟨x, hx, hxu⟩ := u.2
    obtain ⟨y, hy, hyv⟩ := v.2
    apply Subtype.ext
    show (u : G) * v = v * u
    rw [← hxu, ← hyv, ← map_mul, ← map_mul, setLike_mul_comm (s := E) hx hy]
  · obtain ⟨x, hx, rfl⟩ := hz
    rw [← map_pow, hp x hx, map_one]

end CFSG.GH74.QTGen4.Recog.G23.P7.HFactsAux

namespace CFSG.LocalAnalysis.RankThreeTheoremC.GL83P3L34Aux
open CFSG.Open
open Subgroup
open scoped Pointwise

public theorem isElemAbelian_comap_of_injective {A B : Type*} [Group A] [Group B] {f : A →* B}
    (hf : Function.Injective f) {D : Subgroup B} (hD : IsElemAbelian 3 D) :
    IsElemAbelian 3 (D.comap f) := by
  have hcomm := hD.1
  refine ⟨⟨⟨fun a b => ?_⟩⟩, fun z hz => ?_⟩
  · apply Subtype.ext
    show (a : A) * b = b * a
    apply hf
    rw [map_mul, map_mul]
    exact setLike_mul_comm (Subgroup.mem_comap.mp a.2) (Subgroup.mem_comap.mp b.2)
  · apply hf
    rw [map_pow, map_one]
    exact hD.2 _ (Subgroup.mem_comap.mp hz)

end CFSG.LocalAnalysis.RankThreeTheoremC.GL83P3L34Aux

namespace CFSG.AGLEmbedding.CoreE1
open CFSG.Open
variable {X : Type*} [Group X]

public theorem mem_of_central [Finite X] {p : ℕ} (hp : p.Prime) {E A : Subgroup X}
    (hEc : Nat.card E = p ^ 3) (hnc : ∃ x ∈ E, ∃ y ∈ E, x * y ≠ y * x) (hAE : A ≤ E)
    (hAe : IsElemAbelian p A) (hA : Nat.card A = p ^ 2) {u : X} (huE : u ∈ E)
    (hu : ∀ x ∈ E, x * u = u * x) : u ∈ A := by
  by_contra huA
  have hcomm : ∀ x ∈ A, ∀ y ∈ A, x * y = y * x := fun x hx y hy =>
    congrArg Subtype.val (hAe.1.is_comm.comm ⟨x, hx⟩ ⟨y, hy⟩)
  have hrc : ((A : Set X) ∪ {u}).Pairwise Commute := by
    rintro x (hx | hx) y (hy | hy) hxy
    · exact hcomm x hx y hy
    · rw [Set.mem_singleton_iff] at hy
      subst hy
      exact hu x (hAE hx)
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      exact (hu y (hAE hy)).symm
    · rw [Set.mem_singleton_iff] at hx hy
      exact absurd (hx.trans hy.symm) hxy
  have hBcomm := Subgroup.isMulCommutative_closure hrc
  set B := Subgroup.closure ((A : Set X) ∪ {u}) with hB
  have hAB : A ≤ B := fun x hx => Subgroup.subset_closure (Or.inl hx)
  have huB : u ∈ B := Subgroup.subset_closure (Or.inr rfl)
  have hBE : B ≤ E := by
    rw [hB, Subgroup.closure_le]
    rintro x (hx | hx)
    · exact hAE hx
    · rw [Set.mem_singleton_iff] at hx
      rw [hx]
      exact huE
  have hd1 : Nat.card A ∣ Nat.card B := Subgroup.card_dvd_of_le hAB
  have hd2 : Nat.card B ∣ p ^ 3 := hEc ▸ Subgroup.card_dvd_of_le hBE
  obtain ⟨m, hm3, hm⟩ := (Nat.dvd_prime_pow hp).1 hd2
  rw [hA, hm] at hd1
  have hm2 : 2 ≤ m := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).1 hd1
  have hm' : m = 2 ∨ m = 3 := by omega
  rcases hm' with rfl | rfl
  · have : A = B := Subgroup.eq_of_le_of_card_ge hAB (by rw [hA, hm])
    exact huA (this ▸ huB)
  · have : B = E := Subgroup.eq_of_le_of_card_ge hBE (by rw [hEc, hm])
    obtain ⟨x, hx, y, hy, hxy⟩ := hnc
    rw [← this] at hx hy
    exact hxy (congrArg Subtype.val (hBcomm.is_comm.comm ⟨x, hx⟩ ⟨y, hy⟩))

end CFSG.AGLEmbedding.CoreE1

namespace CFSG.AGLEmbedding
open CFSG.Open

public theorem isElemAbelian_of_forall {G : Type*} [Group G] {p : ℕ} (E : Subgroup G)
    (hc : ∀ a ∈ E, ∀ b ∈ E, a * b = b * a) (hp : ∀ a ∈ E, a ^ p = 1) : IsElemAbelian p E :=
  ⟨⟨⟨fun a b => Subtype.ext (hc a a.2 b b.2)⟩⟩, hp⟩

end CFSG.AGLEmbedding

namespace CFSG.Quasithin.C41Pf
open CFSG.Open
open scoped Pointwise

public theorem exists_elemAbelian_of_mulEquiv {X Y : Type*} [Group X] [Group Y] (e : X ≃* Y) {p k : ℕ}
    (h : ∃ E : Subgroup Y, IsElemAbelian p E ∧ Nat.card ↥E = p ^ k) :
    ∃ E : Subgroup X, IsElemAbelian p E ∧ Nat.card ↥E = p ^ k := by
  obtain ⟨E, hE, hEc⟩ := h
  refine ⟨E.map e.symm.toMonoidHom, ⟨⟨⟨fun x y => ?_⟩⟩, ?_⟩, ?_⟩
  · obtain ⟨x', hx', hxx⟩ := x.2
    obtain ⟨y', hy', hyy⟩ := y.2
    apply Subtype.ext
    show (x : X) * y = y * x
    rw [← hxx, ← hyy, ← map_mul, ← map_mul]
    congr 1
    exact congrArg Subtype.val (hE.1.is_comm.comm ⟨x', hx'⟩ ⟨y', hy'⟩)
  · rintro _ ⟨x, hx, rfl⟩
    rw [← map_pow, hE.2 x hx, map_one]
  · rw [← hEc]
    exact Nat.card_congr (Subgroup.equivMapOfInjective E e.symm.toMonoidHom
      e.symm.injective).toEquiv.symm

end CFSG.Quasithin.C41Pf

namespace CFSG.RankThree.S4Free
open Subgroup
open CFSG.Open
variable {G : Type*} [Group G]

public theorem isElemAbelian_of_le {A B : Subgroup G} (hB : IsElemAbelian 2 B) (hAB : A ≤ B) :
    IsElemAbelian 2 A := by
  obtain ⟨hc, hsq⟩ := hB
  have hcomm : ∀ x ∈ B, ∀ y ∈ B, x * y = y * x := fun x hx y hy =>
    congrArg Subtype.val (hc.is_comm.comm ⟨x, hx⟩ ⟨y, hy⟩)
  exact ⟨⟨⟨fun a b => Subtype.ext (hcomm _ (hAB a.2) _ (hAB b.2))⟩⟩, fun a ha => hsq a (hAB ha)⟩

end CFSG.RankThree.S4Free

namespace CFSG.Quasithin.RonanE42.Gen
open CFSG.Open
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem le_pCoreOf_of_normal {P S : Subgroup G} (hSP : S ≤ P) (hS2 : IsPGroup 2 S)
    (hSn : P ≤ Subgroup.normalizer (S : Set G)) : S ≤ pCoreOf 2 P := by
  have hn : (S.subgroupOf P).Normal :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer hSP).mpr hSn
  have hp : IsPGroup 2 (S.subgroupOf P) :=
    hS2.of_equiv (Subgroup.subgroupOfEquivOfLe hSP).symm
  have hle : S.subgroupOf P ≤ CFSG.pCore 2 ↥P := by
    unfold CFSG.pCore; exact le_sSup ⟨hn, hp⟩
  intro x hx
  exact Subgroup.mem_map.mpr ⟨⟨x, hSP hx⟩, hle hx, rfl⟩

end CFSG.Quasithin.RonanE42.Gen

namespace CFSG.AGLEmbedding.P1Lie
open CFSG.Open

public theorem isElemAbelian_range {A G : Type*} [CommGroup A] [Group G] {p : ℕ}
    (hA : ∀ a : A, a ^ p = 1) (φ : A →* G) : IsElemAbelian p φ.range := by
  refine ⟨⟨⟨fun a b => ?_⟩⟩, ?_⟩
  · obtain ⟨x, hx⟩ := a.2
    obtain ⟨y, hy⟩ := b.2
    apply Subtype.ext
    change (a : G) * b = b * a
    rw [← hx, ← hy, ← map_mul, ← map_mul, mul_comm]
  · rintro _ ⟨x, rfl⟩
    rw [← map_pow, hA x, map_one]

end CFSG.AGLEmbedding.P1Lie

namespace CFSG.HardMathSupport.Dickson.Sec6.I1431
open CFSG
open CFSG.Open

public theorem isElemAbelian_range {W G : Type*} [CommGroup W] [Group G] (φ : W →* G) {p : ℕ}
    (hW : ∀ w : W, w ^ p = 1) : IsElemAbelian p φ.range := by
  refine ⟨⟨⟨fun x y => ?_⟩⟩, fun x hx => ?_⟩
  · obtain ⟨u, hu⟩ := x.2
    obtain ⟨v, hv⟩ := y.2
    apply Subtype.ext
    show (x : G) * y = y * x
    rw [← hu, ← hv, ← map_mul, ← map_mul, mul_comm u v]
  · obtain ⟨u, rfl⟩ := hx
    rw [← map_pow, hW u, map_one]

end CFSG.HardMathSupport.Dickson.Sec6.I1431

namespace CFSG.Quasithin.F53.ConfR
open CFSG.Open
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.RankThree.PartTwo.Sec18.Item18ResProof.card_pCoreOf_eq (X : Subgroup G) :
    Nat.card (pCoreOf 2 X) = Nat.card (CFSG.Open.pCore 2 ↥X) :=
  Subgroup.card_map_of_injective (Subgroup.subtype_injective X)

end CFSG.Quasithin.F53.ConfR

namespace CFSG.LocalAnalysis.GLTheoremB.Prop95Iv
open CFSG.Open
open scoped commutatorElement
variable {X : Type} [Group X] [Finite X]

omit [Finite X] in
public theorem g7_comm_of_mem {D : Subgroup X} (hD : IsElemAbelian 3 D) {d d' : X} (hd : d ∈ D)
    (hd' : d' ∈ D) : d * d' = d' * d :=
  congrArg Subtype.val (hD.1.is_comm.comm (⟨d, hd⟩ : D) ⟨d', hd'⟩)

end CFSG.LocalAnalysis.GLTheoremB.Prop95Iv

namespace CFSG.QuasithinUnique.Fin253
open CFSG.Open
open CFSG.Quasithin
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem isElemAbelian_zpowers {p : ℕ} {v : G} (hv : orderOf v = p) :
    IsElemAbelian p (Subgroup.zpowers v) :=
  Quasithin.isElemAbelian_zpowers_of_pow_eq_one (hv ▸ pow_orderOf_eq_one v)

end CFSG.QuasithinUnique.Fin253

namespace CFSG.LocalAnalysis.GLTheoremB.MovingAround.Lemma1315b
open CFSG.Open

public theorem isElemAbelian_range {p : ℕ} {A G' : Type*} [Group A] [Group G'] (f : A →* G')
    (hc : ∀ x y : A, x * y = y * x) (hp : ∀ x : A, x ^ p = 1) : IsElemAbelian p f.range := by
  refine ⟨⟨⟨fun a b => ?_⟩⟩, fun y hy => ?_⟩
  · obtain ⟨x, hx⟩ := MonoidHom.mem_range.1 a.2
    obtain ⟨y, hy⟩ := MonoidHom.mem_range.1 b.2
    apply Subtype.ext
    change (a : G') * b = b * a
    rw [← hx, ← hy, ← map_mul, ← map_mul, hc]
  · obtain ⟨x, rfl⟩ := MonoidHom.mem_range.1 hy
    rw [← map_pow, hp, map_one]

end CFSG.LocalAnalysis.GLTheoremB.MovingAround.Lemma1315b

namespace CFSG.ClassicalInvolution
open CFSG.Open
variable {F : Type} [Group F]

public theorem isElemAbelian_map_subtype {S : Subgroup F} {E' : Subgroup S} (h : IsElemAbelian 2 E') :
    IsElemAbelian 2 (E'.map S.subtype) := by
  obtain ⟨hcomm, hexp⟩ := h
  refine ⟨⟨⟨fun a b => ?_⟩⟩, ?_⟩
  · obtain ⟨a', ha', ha⟩ := Subgroup.mem_map.mp a.2
    obtain ⟨b', hb', hb⟩ := Subgroup.mem_map.mp b.2
    have hab : (⟨a', ha'⟩ : E') * ⟨b', hb'⟩ = ⟨b', hb'⟩ * ⟨a', ha'⟩ :=
      hcomm.is_comm.comm _ _
    have h1 : a' * b' = b' * a' := congrArg Subtype.val hab
    apply Subtype.ext
    show (a : F) * (b : F) = (b : F) * (a : F)
    rw [← ha, ← hb]
    exact congrArg Subtype.val h1
  · intro x hx
    obtain ⟨x', hx', rfl⟩ := Subgroup.mem_map.mp hx
    have h1 : x' ^ 2 = 1 := hexp x' hx'
    simpa using congrArg Subtype.val h1

end CFSG.ClassicalInvolution

namespace CFSG.RankThree.PartTwo.Sec15.Proof15Res8Diag

public theorem _root_.CFSG.Semidihedral.Principal.FiveKernel.card_eq_sixty {X : Type*} [Group X] (e : X ≃* alternatingGroup (Fin 5)) : Nat.card X = 60 := by
  rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, card_alternatingGroup,
    Fintype.card_fin]
  rfl

end CFSG.RankThree.PartTwo.Sec15.Proof15Res8Diag

namespace CFSG.Quasithin.H13.F431.Un.OL
open CFSG.Open
variable {C : Type} {C' : Type} [Group C] [Group C'] (e : C ≃* C')

public theorem isTwoLocal_map {M : Subgroup C} (hM : IsTwoLocal M) : IsTwoLocal (M.map e.toMonoidHom) := by
  obtain ⟨R, hR1, hR2, rfl⟩ := hM
  refine ⟨R.map e.toMonoidHom, fun h => hR1 ?_, ?_, (Subgroup.map_equiv_normalizer_eq R e)⟩
  · exact Subgroup.map_injective e.injective (by rw [h, Subgroup.map_bot])
  · exact hR2.of_equiv (R.equivMapOfInjective e.toMonoidHom e.injective)

end CFSG.Quasithin.H13.F431.Un.OL

namespace CFSG.AGLEmbedding
open CFSG.Open
variable {K : Type*} [Group K]

public theorem isElemAbelian_comap_of_injective {H : Type*} [Group H] {p : ℕ} {f : K →* H}
    (hf : Function.Injective f) {E : Subgroup H} (hE : IsElemAbelian p E) :
    IsElemAbelian p (E.comap f) := by
  have := hE.1
  refine ⟨⟨⟨fun a b => Subtype.ext (hf ?_)⟩⟩, fun x hx => hf ?_⟩
  · rw [Subgroup.coe_mul, Subgroup.coe_mul, map_mul, map_mul]
    exact congrArg Subtype.val (mul_comm' (⟨f a, a.2⟩ : E) ⟨f b, b.2⟩)
  · rw [map_pow, map_one]
    exact hE.2 _ hx

end CFSG.AGLEmbedding

namespace CFSG.Goldschmidt.G52
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem orderOf_eq_two_of_mem {A : Subgroup G} (hA : CFSG.Open.IsElemAbelian 2 A) {a : G}
    (ha : a ∈ A) (ha1 : a ≠ 1) : orderOf a = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact orderOf_eq_prime (hA.2 a ha) ha1

end CFSG.Goldschmidt.G52

namespace CFSG.ClassicalInvolution.PhanP

public theorem isSquare_mul_of_not_isSquare {K : Type} [Field K] [Fintype K] [DecidableEq K] {a b : K}
    (ha : ¬IsSquare a) (hb : ¬IsSquare b) : IsSquare (a * b) := by
  have ha0 : a ≠ 0 := fun h => ha ⟨0, by rw [h]; ring⟩
  have hb0 : b ≠ 0 := fun h => hb ⟨0, by rw [h]; ring⟩
  have h1 : quadraticChar K a = -1 := quadraticChar_neg_one_iff_not_isSquare.2 ha
  have h2 : quadraticChar K b = -1 := quadraticChar_neg_one_iff_not_isSquare.2 hb
  have : quadraticChar K (a * b) = 1 := by
    rw [map_mul, h1, h2]
    norm_num
  exact (quadraticChar_one_iff_isSquare (mul_ne_zero ha0 hb0)).1 this

end CFSG.ClassicalInvolution.PhanP

namespace CFSG.LocalAnalysis.RankThreeTheoremC.SmallRankE3.Parrott.P614.P614B1
open CFSG.Open
open Subgroup
variable {G : Type} [Group G]

public theorem isElemAbelian_subgroupOf {p : ℕ} {E : Subgroup G} (M : Subgroup G)
    (hE : IsElemAbelian p E) : IsElemAbelian p (E.subgroupOf M) := by
  obtain ⟨hcomm, hpow⟩ := hE
  refine ⟨⟨⟨fun a b => Subtype.ext (Subtype.ext ?_)⟩⟩, fun y hy => Subtype.ext (hpow _ hy)⟩
  have h := mul_comm' (⟨a.1.1, Subgroup.mem_subgroupOf.mp a.2⟩ : E)
    ⟨b.1.1, Subgroup.mem_subgroupOf.mp b.2⟩
  have h' := congrArg Subtype.val h
  exact h'

end CFSG.LocalAnalysis.RankThreeTheoremC.SmallRankE3.Parrott.P614.P614B1

namespace CFSG.OddStandard.Solomon75.Sec6SigOdd
open Subgroup
open CFSG
open CFSG.Open
open scoped Pointwise
variable {G : Type*} [Group G]

public theorem orderOf_eq_two_of_mem {E : Subgroup G} (hE : IsElemAbelian 2 E) {x : G} (hx : x ∈ E)
    (hx1 : x ≠ 1) : orderOf x = 2 :=
  orderOf_eq_prime (hE.2 x hx) hx1

end CFSG.OddStandard.Solomon75.Sec6SigOdd

namespace CFSG.AGLEmbedding.CoreD2
open CFSG.Open
variable {X : Type*} [Group X]

public theorem isElemAbelian_closure_pair {p : ℕ} {u v : X} (hu : u ^ p = 1) (hv : v ^ p = 1)
    (huv : u * v = v * u) : IsElemAbelian p (Subgroup.closure ({u, v} : Set X)) := by
  have hrc : ({u, v} : Set X).Pairwise Commute := by
    rintro a (rfl | rfl) b (rfl | rfl) hab
    · exact absurd rfl hab
    · exact huv
    · exact huv.symm
    · exact absurd rfl hab
  have := Subgroup.isMulCommutative_closure hrc
  refine ⟨this, fun g hg => ?_⟩
  induction hg using Subgroup.closure_induction with
  | mem s hs =>
    rcases hs with rfl | rfl
    exacts [hu, hv]
  | one => exact one_pow p
  | mul x y hx hy hx' hy' =>
    rw [(show Commute x y from setLike_mul_comm hx hy).mul_pow, hx', hy', one_mul]
  | inv x hx hx' => rw [inv_pow, hx', inv_one]

end CFSG.AGLEmbedding.CoreD2
