module

public import Mathlib
public import CFSG.Assembly.GL83LieDefs
public import CFSG.Assembly.GL83HalfSplitSection16
public import CFSG.Open.Defs
public import CFSG.Open.GeneratedCore
import CFSG.Assembly.GL83LocalCore

public section

namespace CFSG.Open
open scoped MatrixGroups

noncomputable section

abbrev GLALieTag := @CFSG.Assembly.LargeEvenLieTag

abbrev GLALabel := @CFSG.Assembly.LargeEvenLabel

abbrev GLAInLambda2 := @CFSG.Assembly.LargeEvenInLambda2

abbrev GLAUntwisted := @CFSG.Assembly.LargeEvenUntwisted

abbrev GLASplit := @CFSG.Assembly.LargeEvenSplit

abbrev GLAHalfSplit := @CFSG.Assembly.LargeEvenHalfSplit

abbrev GLASplit16 := @CFSG.Assembly.LargeEvenSplit16

abbrev GLAHalfSplit16 := @CFSG.Assembly.LargeEvenHalfSplit16

abbrev GLAHalfSplitWithE6Four := @CFSG.Assembly.LargeEvenHalfSplitWithE6Four

abbrev GLAGraphAut := @CFSG.Assembly.LargeEvenGraphAut

abbrev GLAInnSet := @CFSG.Assembly.LargeEvenInnSet

abbrev GLAScalars := @CFSG.Assembly.LargeEvenScalars

abbrev GLAProj := @CFSG.Assembly.LargeEvenProj

abbrev GLAProjMk := @CFSG.Assembly.LargeEvenProjMk

abbrev GLASLGroup := @CFSG.Assembly.LargeEvenSLGroup

abbrev GLASUGroup := @CFSG.Assembly.LargeEvenSUGroup

abbrev GLASpForm := @CFSG.Assembly.LargeEvenSpForm

abbrev GLASpGroup := @CFSG.Assembly.LargeEvenSpGroup

abbrev GLAOrthGroup := @CFSG.Assembly.LargeEvenOrthGroup

abbrev GLAOmega := @CFSG.Assembly.LargeEvenOmega

abbrev GLAQPlus := @CFSG.Assembly.LargeEvenQPlus

abbrev GLAMinusIdx := @CFSG.Assembly.LargeEvenMinusIdx

abbrev GLAQMinus := @CFSG.Assembly.LargeEvenQMinus

abbrev GLAGUSet := @CFSG.Assembly.LargeEvenGUSet

abbrev GLAGSpSet := @CFSG.Assembly.LargeEvenGSpSet

abbrev GLAMatConjImage := @CFSG.Assembly.LargeEvenMatConjImage

abbrev GLAMatFieldImage := @CFSG.Assembly.LargeEvenMatFieldImage

abbrev GLAFrobBlock := @CFSG.Assembly.LargeEvenFrobBlock

abbrev GLAPhiQ := @CFSG.Assembly.LargeEvenPhiQ

abbrev GLARawCont := @CFSG.Assembly.LargeEvenRawCont

abbrev GLARecipeLinear := @CFSG.Assembly.LargeEvenRecipeLinear

abbrev GLARecipeUnitary := @CFSG.Assembly.LargeEvenRecipeUnitary

abbrev GLARecipeSymplectic := @CFSG.Assembly.LargeEvenRecipeSymplectic

abbrev GLARecipeOmegaPlus := @CFSG.Assembly.LargeEvenRecipeOmegaPlus

abbrev GLARecipeOmegaMinus := @CFSG.Assembly.LargeEvenRecipeOmegaMinus

abbrev GLACartanG2 := @CFSG.Assembly.LargeEvenCartanG2

abbrev GLACartanF4 := @CFSG.Assembly.LargeEvenCartanF4

abbrev GLACartanD4 := @CFSG.Assembly.LargeEvenCartanD4

abbrev GLACartanE := @CFSG.Assembly.LargeEvenCartanE

abbrev GLARhoE6 := @CFSG.Assembly.LargeEvenRhoE6

abbrev GLARhoD4 := @CFSG.Assembly.LargeEvenRhoD4

abbrev GLARhoF4 := @CFSG.Assembly.LargeEvenRhoF4

abbrev GLAReflect := @CFSG.Assembly.LargeEvenReflect

abbrev GLAIsRoot := @CFSG.Assembly.LargeEvenIsRoot

abbrev GLARootIndex := @CFSG.Assembly.LargeEvenRootIndex

abbrev GLAChevModule := @CFSG.Assembly.LargeEvenChevModule

abbrev GLAChevGL := @CFSG.Assembly.LargeEvenChevGL

abbrev GLAHVec := @CFSG.Assembly.LargeEvenHVec

abbrev GLARootVec := @CFSG.Assembly.LargeEvenRootVec

abbrev GLAStringUp := @CFSG.Assembly.LargeEvenStringUp

abbrev GLAStringDown := @CFSG.Assembly.LargeEvenStringDown

abbrev GLAXOp := @CFSG.Assembly.LargeEvenXOp

abbrev GLAYOp := @CFSG.Assembly.LargeEvenYOp

abbrev GLAChevGroup := @CFSG.Assembly.LargeEvenChevGroup

abbrev GLAEntrywise := @CFSG.Assembly.LargeEvenEntrywise

abbrev GLADiagramMap := @CFSG.Assembly.LargeEvenDiagramMap

abbrev GLADiagMap := @CFSG.Assembly.LargeEvenDiagMap

abbrev GLACenterQuot := @CFSG.Assembly.LargeEvenCenterQuot

abbrev GLACenterMk := @CFSG.Assembly.LargeEvenCenterMk

abbrev GLAChevDiagImage := @CFSG.Assembly.LargeEvenChevDiagImage

abbrev GLAChevIDImage := @CFSG.Assembly.LargeEvenChevIDImage

abbrev GLAParentConjImage := @CFSG.Assembly.LargeEvenParentConjImage

abbrev GLAChevParentIDImage := @CFSG.Assembly.LargeEvenChevParentIDImage

abbrev GLAChevFieldImage := @CFSG.Assembly.LargeEvenChevFieldImage

abbrev GLAChevH := @CFSG.Assembly.LargeEvenChevH

abbrev GLATwistedH := @CFSG.Assembly.LargeEvenTwistedH

abbrev GLATwF4Exp := @CFSG.Assembly.LargeEvenTwF4Exp

abbrev GLATwF4H := @CFSG.Assembly.LargeEvenTwF4H

abbrev GLASzGens := @CFSG.Assembly.LargeEvenSzGens

abbrev GLASzGroup := @CFSG.Assembly.LargeEvenSzGroup

abbrev GLARecipeChevalley := @CFSG.Assembly.LargeEvenRecipeChevalley

abbrev GLARecipeTwisted := @CFSG.Assembly.LargeEvenRecipeTwisted

abbrev GLARecipeSuzuki := @CFSG.Assembly.LargeEvenRecipeSuzuki

abbrev GLARecipeTwF4 := @CFSG.Assembly.LargeEvenRecipeTwF4

abbrev GLARawDatum := @CFSG.Assembly.LargeEvenRawDatum

abbrev GLAMarkProp := @CFSG.Assembly.LargeEvenMarkProp

abbrev GLAMarking := @CFSG.Assembly.LargeEvenMarking

abbrev GLAInduces := @CFSG.Assembly.LargeEvenInduces

abbrev GLAPrimeField := @CFSG.Assembly.LargeEvenPrimeField

abbrev GLAIsU42 := @CFSG.Assembly.LargeEvenIsU42


section Local

variable {G : Type*} [Group G]

@[expose] noncomputable def GLATwoLocalRank (p : ℕ) (G : Type*) [Group G] [Finite G] : ℕ :=
  gl83_local% CFSG.Assembly.GL83Local.twoLocalRank p G

@[expose] def GLABeta (k : ℕ) (G : Type*) [Group G] [Finite G] : Set ℕ :=
  gl83_local% CFSG.Assembly.GL83Local.beta GLATwoLocalRank k G

@[expose] def GLAIsBmax [Finite G] (p : ℕ) (B : Subgroup G) : Prop :=
  gl83_local% CFSG.Assembly.GL83Local.isBmax GLATwoLocalRank p B

@[expose] def GLAPPrimeCore (p : ℕ) (H : Type*) [Group H] : Subgroup H :=
  CFSG.pPrimeCore p H

instance GLAPPrimeCore.normal (p : ℕ) (H : Type*) [Group H] : (GLAPPrimeCore p H).Normal :=
  Subgroup.sSup_normal _ fun _ hN => hN.1

@[expose] def GLAPPrimeCoreOf (p : ℕ) (H : Subgroup G) : Subgroup G :=
  gl83_local% CFSG.Assembly.GL83Local.pPrimeCoreOf GLAPPrimeCore p H

@[expose] noncomputable def GLAWeakCore [Finite G] (p : ℕ) (P : Subgroup G) : Subgroup G :=
  gl83_local% CFSG.Assembly.GL83Local.weakCore p P

@[expose] def GLAWeakCoreLocal (G : Type*) [Group G] [Finite G] (p : ℕ) : Prop :=
  gl83_local% CFSG.Assembly.GL83Local.weakCoreLocal G GLAWeakCore p

@[expose] def GLADelta (p : ℕ) (D : Subgroup G) : Subgroup G :=
  ⨅ (d : G) (_ : d ∈ D) (_ : d ≠ 1), GLAPPrimeCoreOf p (Subgroup.centralizer ({d} : Set G))

@[expose] def GLADeltaZero (G : Type*) [Group G] [Finite G] (p : ℕ) : Prop :=
  ∀ B : Subgroup G, GLAIsBmax p B → ∀ D : Subgroup G, D ≤ B → IsElemAbelian p D →
    Nat.card D = p ^ 2 →
      (5 ≤ p → Odd (Nat.card (GLADelta p D))) ∧
        (p = 3 → Odd (Nat.card (⁅GLADelta p D, B⁆ : Subgroup G)))

@[expose] def GLAIsMaxTwoLocal (M : Subgroup G) : Prop :=
  gl83_local% CFSG.Assembly.GL83Local.isMaxTwoLocal M

abbrev GLASymplecticType := @CFSG.Assembly.LargeEvenSymplecticType

@[expose] def GLAGF2Type (G : Type*) [Group G] [Finite G] : Prop :=
  gl83_local% CFSG.Assembly.GL83Local.gf2Type G GLAIsMaxTwoLocal @GLASymplecticType @GLAIsBmax

@[expose] def GLALayer (H : Subgroup G) : Subgroup G :=
  gl83_local% CFSG.Assembly.GL83Local.layer @IsComponentOf H

@[expose] def GLAPComponent (p : ℕ) (X L : Subgroup G) : Prop :=
  gl83_local% CFSG.Assembly.GL83Local.pComponent @IsComponentOf @IsSubnormal GLAPPrimeCore p X L

@[expose] def GLAPLayer (p : ℕ) (X : Subgroup G) : Subgroup G :=
  gl83_local% CFSG.Assembly.GL83Local.pLayer GLAPComponent p X

@[expose] def GLASStar [Finite G] (p : ℕ) (B : Subgroup G) (x : G) (L : Subgroup G) : Prop :=
  gl83_local% CFSG.Assembly.GL83Local.sStar @IsComponentOf @GLAIsBmax p B x L

@[expose] def GLASHat [Finite G] (p : ℕ) (B : Subgroup G) (x : G) (L : Subgroup G) : Prop :=
  gl83_local% CFSG.Assembly.GL83Local.sHat @GLAIsBmax GLAPComponent GLAPPrimeCoreOf p B x L

@[expose] def GLAStdSubPre (p : ℕ) (B : Subgroup G) (x : G) (L D K : Subgroup G) : Prop :=
  gl83_local% CFSG.Assembly.GL83Local.stdSubPre @IsComponentOf GLALayer p B x L D K

abbrev GLASmall := @CFSG.Assembly.LargeEvenSmall

@[expose] def GLAStdSub (p : ℕ) (B : Subgroup G) (x : G) (L D K : Subgroup G) : Prop :=
  gl83_local% CFSG.Assembly.GL83Local.stdSub GLAStdSubPre GLASmall p B x L D K

@[expose] def GLANeighbor (p : ℕ) (x y : G) (J D K : Subgroup G) : Prop :=
  gl83_local% CFSG.Assembly.GL83Local.neighbor GLAPLayer GLAPPrimeCoreOf p x y J D K

@[expose] def GLAIsNeighborOf [Finite G] (p : ℕ) (B : Subgroup G) (x : G) (L : Subgroup G) (y : G)
    (J : Subgroup G) : Prop :=
  gl83_local% CFSG.Assembly.GL83Local.isNeighborOf (GLASHat p B) (GLAStdSub p B x L)
      (GLANeighbor p x) y J

@[expose] def GLAStandardType [Finite G] (p : ℕ) (B : Subgroup G) (x : G) (L : Subgroup G) : Prop :=
  CFSG.Assembly.LargeEvenStandardTypeOf p B x L (GLAIsNeighborOf p B x L) (GLAStdSub p B x L)
    (GLASHat p B) (GLANeighbor p x) (GLAPPrimeCoreOf p)

end Local

end

end CFSG.Open

end

namespace CFSG.HardMathSupport.Solomon.Coordinator
open scoped commutatorElement
variable {Y : Type*} [Group Y]

public theorem _root_.CFSG.HardMathSupport.Solomon.LocalBalance.Lemma55Ns.t4_isPGroup_center [Finite Y] {p : ℕ} (hp : p.Prime)
    (h : CFSG.Open.GLAPPrimeCore p Y = ⊥) : IsPGroup p (Subgroup.center Y) := by
  intro z
  obtain ⟨a, m, hpm, hn⟩ :=
    Nat.exists_eq_pow_mul_and_not_dvd (orderOf_pos (z : Y)).ne' p hp.ne_one
  refine ⟨a, Subtype.ext ?_⟩
  obtain ⟨y, hy⟩ : ∃ y : Y, y = (z : Y) ^ p ^ a := ⟨_, rfl⟩
  have hyc : y ∈ Subgroup.center Y := hy ▸ Subgroup.pow_mem _ z.2 _
  have hym : y ^ m = 1 := by rw [hy, ← pow_mul, ← hn, pow_orderOf_eq_one]
  have hcop : Nat.Coprime p (Nat.card (Subgroup.zpowers y)) := by
    rw [Nat.card_zpowers]
    exact Nat.Coprime.coprime_dvd_right (orderOf_dvd_of_pow_eq_one hym)
      ((Nat.Prime.coprime_iff_not_dvd hp).2 hpm)
  have hN : (Subgroup.zpowers y).Normal := by
    refine ⟨fun n hn g => ?_⟩
    have hnc : n ∈ Subgroup.center Y := (Subgroup.zpowers_le.2 hyc) hn
    rw [Subgroup.mem_center_iff.1 hnc g, mul_inv_cancel_right]
    exact hn
  have hle : Subgroup.zpowers y ≤ CFSG.Open.GLAPPrimeCore p Y := le_sSup ⟨hN, hcop⟩
  rw [h] at hle
  have h1 : y = 1 := Subgroup.mem_bot.1 (hle (Subgroup.mem_zpowers y))
  rw [Subgroup.coe_pow, Subgroup.coe_one, ← hy, h1]

end CFSG.HardMathSupport.Solomon.Coordinator

namespace CFSG.HardMathSupport.Solomon.Coordinator
open CFSG.Open

public theorem i271h_center_isPGroup {p : ℕ} (hp : p.Prime) {Y : Type*} [Group Y] [Finite Y]
    (hO : GLAPPrimeCore p Y = ⊥) : IsPGroup p (Subgroup.center Y) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [IsPGroup.iff_orderOf]
  rintro ⟨g, hg⟩
  rw [Subgroup.orderOf_mk]
  obtain ⟨k, m, hm, hkm⟩ := Nat.exists_eq_pow_mul_and_not_dvd (orderOf_pos g).ne' p hp.ne_one
  refine ⟨k, ?_⟩
  have hy : orderOf (g ^ (p ^ k)) = m := by
    rw [orderOf_pow_of_dvd (pow_ne_zero _ hp.ne_zero) (hkm ▸ dvd_mul_right _ _), hkm,
      Nat.mul_div_cancel_left _ (pow_pos hp.pos _)]
  have hnormal : (Subgroup.zpowers (g ^ (p ^ k))).Normal :=
    Subgroup.normal_of_le_center (Subgroup.zpowers_le.mpr (Subgroup.pow_mem _ hg _))
  have hcop : Nat.Coprime p (Nat.card (Subgroup.zpowers (g ^ (p ^ k)))) := by
    rw [Nat.card_zpowers, hy]
    exact (Nat.Prime.coprime_iff_not_dvd hp).2 hm
  have hle : Subgroup.zpowers (g ^ (p ^ k)) ≤ GLAPPrimeCore p Y := le_sSup ⟨hnormal, hcop⟩
  rw [hO] at hle
  have h1 : g ^ (p ^ k) = 1 := Subgroup.mem_bot.mp (hle (Subgroup.mem_zpowers _))
  rw [h1, orderOf_one] at hy
  rw [hkm, ← hy, mul_one]

end CFSG.HardMathSupport.Solomon.Coordinator

namespace CFSG.HardMathSupport.Solomon.UniquenessMaximal
open CFSG.Open
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.LocalAnalysis.GLTheoremA.S11.basic_mem_glaPPrimeCoreOf {p : ℕ} {A : Subgroup G} {g : G} :
    g ∈ GLAPPrimeCoreOf p A ↔ ∃ h : g ∈ A, (⟨g, h⟩ : ↥A) ∈ GLAPPrimeCore p ↥A := by
  unfold GLAPPrimeCoreOf
  constructor
  · intro h
    obtain ⟨a, ha, rfl⟩ := Subgroup.mem_map.1 h
    exact ⟨a.2, ha⟩
  · rintro ⟨h, h'⟩
    exact Subgroup.mem_map.2 ⟨⟨g, h⟩, h', rfl⟩

end CFSG.HardMathSupport.Solomon.UniquenessMaximal

namespace CFSG.LocalAnalysis.GLTheoremA
open CFSG.Open
open scoped commutatorElement
variable {G : Type} [Group G]

end CFSG.LocalAnalysis.GLTheoremA

namespace CFSG.LocalAnalysis.GLTheoremA
open CFSG.Open
open scoped commutatorElement
variable {G : Type} [Group G]

public theorem chev_mem_glaPPrimeCoreOf_iff {p : ℕ} {L : Subgroup G} {x : G} (hx : x ∈ L) :
    x ∈ GLAPPrimeCoreOf p L ↔ (⟨x, hx⟩ : ↥L) ∈ GLAPPrimeCore p ↥L := by
  constructor
  · rintro ⟨y, hy, hyx⟩
    have : y = ⟨x, hx⟩ := Subtype.ext hyx
    exact this ▸ hy
  · intro h
    exact ⟨⟨x, hx⟩, h, rfl⟩

end CFSG.LocalAnalysis.GLTheoremA

namespace CFSG.LocalAnalysis.GLTheoremA
open scoped commutatorElement
open CFSG.Open

public theorem _root_.CFSG.LocalAnalysis.GLTheoremA.K1419.glaPPrimeCoreOf_eq_map' {G : Type} [Group G] (p : ℕ) (X : Subgroup G) :
    GLAPPrimeCoreOf p X = (GLAPPrimeCore p ↥X).map X.subtype := rfl

end CFSG.LocalAnalysis.GLTheoremA

namespace CFSG.HardMathSupport.Dickson.I271
open CFSG.Open

public theorem _root_.CFSG.LocalAnalysis.GLTheoremA.GLAPPrimeCoreOf_conj {G : Type} [Group G] (p : ℕ) (T : Subgroup G) {t w : G}
    (ht : t ∈ T) (hw : w ∈ GLAPPrimeCoreOf p T) : t * w * t⁻¹ ∈ GLAPPrimeCoreOf p T := by
  obtain ⟨w₀, hw₀, rfl⟩ := hw
  exact ⟨⟨t, ht⟩ * w₀ * ⟨t, ht⟩⁻¹, (GLAPPrimeCore.normal p ↥T).conj_mem w₀ hw₀ ⟨t, ht⟩, rfl⟩

end CFSG.HardMathSupport.Dickson.I271

namespace CFSG.LocalAnalysis.GLTheoremA
open CFSG.Open
open Subgroup
open scoped Pointwise commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem idiag_mem_core_of_mk_eq_one {p : ℕ} {X : Subgroup G} {u : G} (hu : u ∈ X)
    (h : (QuotientGroup.mk' (GLAPPrimeCore p ↥X) ⟨u, hu⟩ : ↥X ⧸ GLAPPrimeCore p ↥X) = 1) :
    u ∈ GLAPPrimeCoreOf p X := by
  rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at h
  exact Subgroup.mem_map.2 ⟨⟨u, hu⟩, h, rfl⟩

end CFSG.LocalAnalysis.GLTheoremA

namespace CFSG.LocalAnalysis.GLTheoremA.S8
open CFSG.Open
open scoped commutatorElement Pointwise
variable {G : Type} [Group G] [Finite G] {p : ℕ}

omit [Finite G] in
public theorem mem_core_iff {L : Subgroup G} (x : ↥L) :
    x ∈ GLAPPrimeCore p ↥L ↔ (x : G) ∈ GLAPPrimeCoreOf p L :=
  (Subgroup.mem_map_iff_mem (f := L.subtype) L.subtype_injective).symm

end CFSG.LocalAnalysis.GLTheoremA.S8

namespace CFSG.LocalAnalysis.GLTheoremA.I113
open CFSG.Open
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.LocalAnalysis.GLTheoremA.S9.l94t_mk_eq_one_iff {p : ℕ} {X : Subgroup G} {x : G} (hx : x ∈ X) :
    QuotientGroup.mk' (GLAPPrimeCore p ↥X) ⟨x, hx⟩ = 1 ↔ x ∈ GLAPPrimeCoreOf p X := by
  rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
  constructor
  · intro h
    exact ⟨⟨x, hx⟩, h, rfl⟩
  · rintro ⟨y, hy, hyx⟩
    have : y = ⟨x, hx⟩ := Subtype.ext hyx
    exact this ▸ hy

end CFSG.LocalAnalysis.GLTheoremA.I113

namespace CFSG.LocalAnalysis.GLTheoremA
open CFSG.Open
open scoped commutatorElement

public theorem cq_glaPComponent_ne_bot {G : Type*} [Group G] {p : ℕ} {X L : Subgroup G}
    (h : GLAPComponent p X L) : L ≠ ⊥ := by
  intro hL
  have h3 := h.2.2.1
  subst hL
  have hbot : ((⊥ : Subgroup G).subgroupOf X).map (QuotientGroup.mk' (GLAPPrimeCore p ↥X)) = ⊥ := by
    rw [Subgroup.bot_subgroupOf, Subgroup.map_bot]
  rw [hbot] at h3
  obtain ⟨-, hsimple⟩ := h3.2.2
  have := hsimple.toNontrivial
  have hss : Subsingleton (↥(⊥ : Subgroup (↥X ⧸ GLAPPrimeCore p ↥X)) ⧸
      Subgroup.center ↥(⊥ : Subgroup (↥X ⧸ GLAPPrimeCore p ↥X))) :=
    Quotient.instSubsingletonQuotient _
  exact (not_subsingleton_iff_nontrivial.2 inferInstance) hss

end CFSG.LocalAnalysis.GLTheoremA

namespace CFSG.HardMathSupport.Solomon.LocalBalance
open CFSG.Open
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.LocalAnalysis.GLTheoremB.MovingAround.glaPComponent_ne_bot' {p : ℕ} {X L : Subgroup G} (h : GLAPComponent p X L) : L ≠ ⊥ := by
  intro hL
  have h3 := h.2.2.1
  subst hL
  have hbot : ((⊥ : Subgroup G).subgroupOf X).map (QuotientGroup.mk' (GLAPPrimeCore p ↥X)) = ⊥ := by
    rw [Subgroup.bot_subgroupOf, Subgroup.map_bot]
  rw [hbot] at h3
  obtain ⟨-, hsimple⟩ := h3.2.2
  have := hsimple.toNontrivial
  have hss : Subsingleton (↥(⊥ : Subgroup (↥X ⧸ GLAPPrimeCore p ↥X)) ⧸
      Subgroup.center ↥(⊥ : Subgroup (↥X ⧸ GLAPPrimeCore p ↥X))) :=
    Quotient.instSubsingletonQuotient _
  exact (not_subsingleton_iff_nontrivial.2 inferInstance) hss

end CFSG.HardMathSupport.Solomon.LocalBalance

namespace CFSG.LocalAnalysis.GLTheoremA.S3
open CFSG.Open
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.LocalAnalysis.GLTheoremA.l49b_le_glaPPrimeCoreOf {p : ℕ} {N K : Subgroup G} (hNK : N ≤ K)
    (hKN : K ≤ Subgroup.normalizer (N : Set G)) (hcop : Nat.Coprime p (Nat.card N)) :
    N ≤ GLAPPrimeCoreOf p K := by
  have hn : (N.subgroupOf K).Normal := (Subgroup.normal_subgroupOf_iff_le_normalizer hNK).2 hKN
  have hcard : Nat.card (N.subgroupOf K) = Nat.card N :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hNK).toEquiv
  have hle : N.subgroupOf K ≤ GLAPPrimeCore p ↥K := le_sSup ⟨hn, hcard ▸ hcop⟩
  intro n hn'
  exact ⟨⟨n, hNK hn'⟩, hle hn', rfl⟩

end CFSG.LocalAnalysis.GLTheoremA.S3

namespace CFSG.HardMathSupport.Solomon.UniquenessMaximal
open CFSG.Open
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.LocalAnalysis.GLTheoremA.glaPLayer_le_self_S4S {p : ℕ} (X : Subgroup G) : GLAPLayer p X ≤ X :=
  sSup_le fun _ hL => hL.1

end CFSG.HardMathSupport.Solomon.UniquenessMaximal

namespace CFSG.LocalAnalysis.GLTheoremA.S10
open CFSG.Open
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G] {p : ℕ}

omit [Finite G] in
public theorem _root_.CFSG.HardMathSupport.Solomon.Proving.lbUp_layer_le_self (p : ℕ) (X : Subgroup G) : GLAPLayer p X ≤ X := sSup_le fun _ hK => hK.1

end CFSG.LocalAnalysis.GLTheoremA.S10

namespace CFSG.HardMathSupport.Solomon.UniquenessMaximal
open CFSG.Open
variable {G : Type} [Group G] [Finite G]

end CFSG.HardMathSupport.Solomon.UniquenessMaximal

namespace CFSG.LocalAnalysis.GLTheoremA.S3
open CFSG.Open
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.HardMathSupport.Solomon.UniquenessMaximal.Sec7.glaPPrimeCoreOf_le_self' (p : ℕ) (L : Subgroup G) : GLAPPrimeCoreOf p L ≤ L :=
  Subgroup.map_subtype_le _

end CFSG.LocalAnalysis.GLTheoremA.S3

namespace CFSG.LocalAnalysis.GLTheoremA.S8.L89
open CFSG.Open
open scoped commutatorElement
variable {G : Type} [Group G]

public theorem _root_.CFSG.LocalAnalysis.GLTheoremB.MovingAround.Lemma138.glaPLayer_le_self [Finite G] (p : ℕ) (H : Subgroup G) : GLAPLayer p H ≤ H :=
  sSup_le fun _ hJ => hJ.1

end CFSG.LocalAnalysis.GLTheoremA.S8.L89

namespace CFSG.HardMathSupport.Solomon.LocalBalance.Lemma53Ns
open CFSG.Open
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem A6a_le_primeCore {p : ℕ} {Z N : Subgroup G} (hNZ : N ≤ Z) (hn : (N.subgroupOf Z).Normal)
    (hcop : Nat.Coprime p (Nat.card N)) : N ≤ GLAPPrimeCoreOf p Z := by
  have hcop' : Nat.Coprime p (Nat.card (N.subgroupOf Z)) := by
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hNZ).toEquiv]
    exact hcop
  intro y hy
  exact ⟨⟨y, hNZ hy⟩,
    le_sSup (show N.subgroupOf Z ∈ {N : Subgroup ↥Z | N.Normal ∧ Nat.Coprime p (Nat.card N)} from
      ⟨hn, hcop'⟩) ((Subgroup.mem_subgroupOf).2 hy), rfl⟩

end CFSG.HardMathSupport.Solomon.LocalBalance.Lemma53Ns

namespace CFSG.LocalAnalysis.GLTheoremA.FR
open CFSG.Open
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem ipart_eq_sSup {p : ℕ} (X : Subgroup G) :
    GLAPLayer p X = sSup {J | GLAPComponent p X J} := rfl

end CFSG.LocalAnalysis.GLTheoremA.FR

namespace CFSG.HardMathSupport.Timmesfeld.Balance
open CFSG
open CFSG.Open
open scoped commutatorElement

public theorem map_gLAPPrimeCore_mulEquiv_le (p : ℕ) {A B : Type*} [Group A] [Group B] (e : A ≃* B) :
    (GLAPPrimeCore p A).map e.toMonoidHom ≤ GLAPPrimeCore p B := by
  rw [Subgroup.map_le_iff_le_comap]
  refine sSup_le fun N hN => ?_
  rw [← Subgroup.map_le_iff_le_comap]
  refine le_sSup ⟨hN.1.map e.toMonoidHom e.surjective, ?_⟩
  have h : Nat.card (N.map e.toMonoidHom) = Nat.card N :=
    Subgroup.card_map_of_injective e.injective
  rw [h]
  exact hN.2

end CFSG.HardMathSupport.Timmesfeld.Balance

namespace CFSG.LocalAnalysis.GLTheoremA
open CFSG.Open
open scoped commutatorElement Pointwise
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem hat_le_glaPPrimeCoreOf {p : ℕ} (hp : p.Prime) {M W : Subgroup G} (hWM : W ≤ M)
    (hW : M ≤ Subgroup.normalizer (W : Set G)) (hcop : ¬ p ∣ Nat.card W) :
    W ≤ GLAPPrimeCoreOf p M := by
  have hN : (W.subgroupOf M).Normal := (Subgroup.normal_subgroupOf_iff_le_normalizer hWM).2 hW
  have hc : Nat.card (W.subgroupOf M) = Nat.card W :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hWM).toEquiv
  have hle : W.subgroupOf M ≤ GLAPPrimeCore p ↥M :=
    le_sSup ⟨hN, by rw [hc]; exact (Nat.Prime.coprime_iff_not_dvd hp).2 hcop⟩
  calc W = (W.subgroupOf M).map M.subtype := (Subgroup.map_subgroupOf_eq_of_le hWM).symm
    _ ≤ GLAPPrimeCoreOf p M := Subgroup.map_mono hle

end CFSG.LocalAnalysis.GLTheoremA

namespace CFSG.LocalAnalysis.GLTheoremA.S2019
open CFSG.Open
open scoped commutatorElement
variable {Ω : Type} [Group Ω] [Finite Ω]

omit [Finite Ω] in
public theorem glaPPrimeCoreOf_eq_bot {p : ℕ} {S : Subgroup Ω} (hSp : GLAPPrimeCore p ↥S = ⊥) :
    GLAPPrimeCoreOf p S = ⊥ := by
  unfold GLAPPrimeCoreOf
  show (GLAPPrimeCore p ↥S).map S.subtype = ⊥
  rw [hSp, Subgroup.map_bot]

end CFSG.LocalAnalysis.GLTheoremA.S2019

namespace CFSG.LocalAnalysis.GLTheoremA
open CFSG.Open

public theorem td4g2_comp_ne_bot {H : Type} [Group H] [Finite H] {p : ℕ} {Y : Subgroup H}
    (h : GLAPLayer p Y ≠ ⊥) : ∃ K : Subgroup H, GLAPComponent p Y K ∧ K ≠ ⊥ := by
  by_contra hc
  push Not at hc
  apply h
  unfold GLAPLayer
  exact le_bot_iff.1 (sSup_le fun K hK => (hc K hK).le)

end CFSG.LocalAnalysis.GLTheoremA

namespace CFSG.LocalAnalysis.GLTheoremA
open CFSG.Open
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem y5x_mem_primeCore_iff {K : Subgroup G} (z : ↥K) :
    z ∈ GLAPPrimeCore 3 ↥K ↔ (z : G) ∈ GLAPPrimeCoreOf 3 K := by
  constructor
  · intro h
    exact ⟨z, h, rfl⟩
  · rintro ⟨w, hw, hwz⟩
    have hwz' : w = z := Subtype.ext hwz
    exact hwz' ▸ hw

end CFSG.LocalAnalysis.GLTheoremA

namespace CFSG.LocalAnalysis.GLTheoremB.MovingAround.Claims1110d
open CFSG.Open
open scoped Pointwise
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem barX_ne_bot_of_glaPComponent {p : ℕ} {X J : Subgroup G} (hJ : GLAPComponent p X J) :
    (J.subgroupOf X).map (QuotientGroup.mk' (GLAPPrimeCore p ↥X)) ≠ ⊥ := by
  intro hbot
  have h3 := hJ.2.2.1
  rw [hbot] at h3
  obtain ⟨-, hsimple⟩ := h3.2.2
  have := hsimple.toNontrivial
  have hss : Subsingleton (↥(⊥ : Subgroup (↥X ⧸ GLAPPrimeCore p ↥X)) ⧸
      Subgroup.center ↥(⊥ : Subgroup (↥X ⧸ GLAPPrimeCore p ↥X))) :=
    Quotient.instSubsingletonQuotient _
  exact (not_subsingleton_iff_nontrivial.2 inferInstance) hss

end CFSG.LocalAnalysis.GLTheoremB.MovingAround.Claims1110d

namespace CFSG.HardMathSupport.Solomon.LocalBalance.Lemma210Ns
open CFSG.Open
open scoped Pointwise
set_option linter.unusedSectionVars false

public theorem K1a_layer_le {G : Type*} [Group G] (p : ℕ) (X : Subgroup G) : GLAPLayer p X ≤ X :=
  sSup_le fun _ hL => hL.1

end CFSG.HardMathSupport.Solomon.LocalBalance.Lemma210Ns

namespace CFSG.OddTranspositions.PartFour
open CFSG.Open

public theorem plus_singular {V : Type} [AddCommGroup V] [Module (ZMod 2) V] (k : ℕ)
    (b : Module.Basis (Fin k ⊕ Fin k) (ZMod 2) V) (Q : QuadraticForm (ZMod 2) V)
    (hb : ∀ v, Q v = GLAQPlus (ZMod 2) k (b.equivFun v)) :
    Module.finrank (ZMod 2)
        (Submodule.span (ZMod 2) (Set.range fun i : Fin k => b (Sum.inl i))) = k ∧
      ∀ u ∈ Submodule.span (ZMod 2) (Set.range fun i : Fin k => b (Sum.inl i)), Q u = 0 := by
  have hli : LinearIndependent (ZMod 2) (fun i : Fin k => b (Sum.inl i)) :=
    b.linearIndependent.comp (fun i : Fin k => Sum.inl i) Sum.inl_injective
  refine ⟨?_, ?_⟩
  · rw [finrank_span_eq_card hli, Fintype.card_fin]
  · intro u hu
    have hsupp : ((b.repr u).support : Set (Fin k ⊕ Fin k)) ⊆
        Set.range (fun i : Fin k => Sum.inl i) := by
      have hu' : u ∈ Submodule.span (ZMod 2)
          (b '' Set.range (fun i : Fin k => Sum.inl i)) := by
        simpa only [Set.range_comp'] using hu
      exact (b.mem_span_image).1 hu'
    have hzero : ∀ j : Fin k, b.equivFun u (Sum.inr j) = 0 := by
      intro j
      have hmem : Sum.inr j ∉ (b.repr u).support := by
        intro hmem
        obtain ⟨i, hi⟩ := hsupp hmem
        exact Sum.inl_ne_inr hi
      simpa only [Module.Basis.equivFun_apply] using Finsupp.notMem_support_iff.mp hmem
    rw [hb u]
    change (∑ i : Fin k, b.equivFun u (Sum.inl i) * b.equivFun u (Sum.inr i)) = 0
    exact Finset.sum_eq_zero fun i _ => by rw [hzero i, mul_zero]

end CFSG.OddTranspositions.PartFour

namespace CFSG.OddTranspositions.PartFour
open CFSG.Open

public theorem quadMinus_reindex {V : Type} [AddCommGroup V] [Module (ZMod 2) V] (k : ℕ)
    (b : Module.Basis (GLAMinusIdx (k - 1)) (ZMod 2) V) (v : V) :
    GLAQMinus (k - 1) (1 : ZMod 2) 1 (b.equivFun v) =
      StatedQuadMinus k (ZMod 2) 1 1
        ((b.reindex (Equiv.sumAssoc (Fin (k - 1)) (Fin (k - 1)) (Fin 2))).equivFun v) := by
  set e : (Fin (k - 1) ⊕ Fin (k - 1)) ⊕ Fin 2 ≃ Fin (k - 1) ⊕ (Fin (k - 1) ⊕ Fin 2) :=
    Equiv.sumAssoc (Fin (k - 1)) (Fin (k - 1)) (Fin 2) with he
  set w : (Fin (k - 1) ⊕ Fin (k - 1)) ⊕ Fin 2 → ZMod 2 := b.equivFun v with hw
  have hw' : (b.reindex e).equivFun v = w ∘ e.symm := by
    funext x
    simp only [hw, Function.comp_apply, Module.Basis.equivFun_apply,
      Module.Basis.repr_reindex_apply]
  rw [hw']
  change (∑ i : Fin (k - 1), w (Sum.inl (Sum.inl i)) * w (Sum.inl (Sum.inr i))) +
      w (Sum.inr 0) ^ 2 + 1 * w (Sum.inr 0) * w (Sum.inr 1) + 1 * w (Sum.inr 1) ^ 2 =
    (∑ i : Fin (k - 1), (w ∘ e.symm) (Sum.inl i) * (w ∘ e.symm) (Sum.inr (Sum.inl i))) +
      (w ∘ e.symm) (Sum.inr (Sum.inr 0)) ^ 2 +
      1 * (w ∘ e.symm) (Sum.inr (Sum.inr 0)) * (w ∘ e.symm) (Sum.inr (Sum.inr 1)) +
      1 * (w ∘ e.symm) (Sum.inr (Sum.inr 1)) ^ 2
  simp only [he, Function.comp_apply, Equiv.sumAssoc_symm_apply_inl,
    Equiv.sumAssoc_symm_apply_inr_inl, Equiv.sumAssoc_symm_apply_inr_inr]

end CFSG.OddTranspositions.PartFour

namespace CFSG.LocalAnalysis.GLTheoremB.MovingAround.Sec12b
open CFSG.Open
open scoped Pointwise
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.LocalAnalysis.GLTheoremB.MovingAround.Lemma124.comp_le_aux {p : ℕ} {X L : Subgroup G} (h : GLAPComponent p X L) : L ≤ X :=
  h.1

end CFSG.LocalAnalysis.GLTheoremB.MovingAround.Sec12b

namespace CFSG.HardMathSupport.Solomon.LocalBalance.Lemma514CoverNs
open CFSG.Open
open scoped Matrix
set_option linter.unusedSectionVars false
variable {G : Type} [Group G] [Finite G]

public theorem p7a_layer_le (Z : Subgroup G) : GLAPLayer 3 Z ≤ Z :=
  sSup_le fun _ hL => hL.1

end CFSG.HardMathSupport.Solomon.LocalBalance.Lemma514CoverNs

namespace CFSG.HardMathSupport.Solomon.LocalBalance.Lemma27Ns
open CFSG.Open
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem bf_layer_le (X : Subgroup G) : GLAPLayer 3 X ≤ X :=
  sSup_le fun _ hL => hL.1

end CFSG.HardMathSupport.Solomon.LocalBalance.Lemma27Ns

namespace CFSG.LocalAnalysis.GLTheoremA
open CFSG.Open
open scoped commutatorElement

public theorem _root_.CFSG.HardMathSupport.Solomon.Proving.val_mem_GLAPPrimeCoreOf_iff {G : Type} [Group G] {p : ℕ} {H : Subgroup G} (x : ↥H) :
    (x : G) ∈ GLAPPrimeCoreOf p H ↔ x ∈ GLAPPrimeCore p ↥H := by
  show (x : G) ∈ (GLAPPrimeCore p ↥H).map H.subtype ↔ _
  constructor
  · intro h
    obtain ⟨y, hy, hyx⟩ := Subgroup.mem_map.1 h
    have hxy : y = x := Subtype.ext hyx
    exact hxy ▸ hy
  · intro h
    exact Subgroup.mem_map.2 ⟨x, h, rfl⟩

end CFSG.LocalAnalysis.GLTheoremA

namespace CFSG.LocalAnalysis.GLTheoremA.KU6D0
open CFSG.Open
open scoped commutatorElement
variable {G : Type} [Group G]

public theorem _root_.CFSG.HardMathSupport.Solomon.UniquenessMaximal.core_le_self (J : Subgroup G) : GLAPPrimeCoreOf 3 J ≤ J := by
  unfold GLAPPrimeCoreOf
  exact Subgroup.map_subtype_le _

end CFSG.LocalAnalysis.GLTheoremA.KU6D0

namespace CFSG.LocalAnalysis.GLTheoremA.T266U6
open CFSG.Open
open scoped commutatorElement
variable {Ω : Type} [Group Ω] {S : Subgroup Ω}

public theorem tr_coreOf_eq_bot (hcore : GLAPPrimeCore 3 ↥S = ⊥) : GLAPPrimeCoreOf 3 S = ⊥ := by
  show (GLAPPrimeCore 3 ↥S).map S.subtype = ⊥
  rw [hcore, Subgroup.map_bot]

end CFSG.LocalAnalysis.GLTheoremA.T266U6

namespace CFSG.HardMathSupport.Solomon.LocalBalance.Lemma56Ns
open CFSG.Open
variable {G : Type*} [Group G]

public theorem mk_comm_of_mem {X : Subgroup G} {u v : G} (hu : u ∈ X) (hv : v ∈ X)
    (h : u * v * u⁻¹ * v⁻¹ ∈ GLAPPrimeCoreOf 3 X) :
    QuotientGroup.mk' (GLAPPrimeCore 3 ↥X) ⟨u, hu⟩ * QuotientGroup.mk' (GLAPPrimeCore 3 ↥X) ⟨v, hv⟩ =
      QuotientGroup.mk' (GLAPPrimeCore 3 ↥X) ⟨v, hv⟩ * QuotientGroup.mk' (GLAPPrimeCore 3 ↥X) ⟨u, hu⟩ := by
  obtain ⟨c, hc1, hc2⟩ := h
  have hcc : c = ⟨u, hu⟩ * ⟨v, hv⟩ * ⟨u, hu⟩⁻¹ * ⟨v, hv⟩⁻¹ := Subtype.ext (by simpa using hc2)
  have h1 : QuotientGroup.mk' (GLAPPrimeCore 3 ↥X) c = 1 := (QuotientGroup.eq_one_iff _).2 hc1
  rw [hcc, map_mul, map_mul, map_mul, map_inv, map_inv] at h1
  rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at h1
  exact h1

end CFSG.HardMathSupport.Solomon.LocalBalance.Lemma56Ns

namespace CFSG.HardMathSupport.Solomon.LocalBalance.Lemma53Ns
open CFSG.Open
variable {Y : Type} [Group Y] [Finite Y]

omit [Finite Y] in
public theorem A4_core_top (hcore : GLAPPrimeCore 3 Y = ⊥) : GLAPPrimeCoreOf 3 (⊤ : Subgroup Y) = ⊥ := by
  unfold GLAPPrimeCoreOf GLAPPrimeCore
  rw [← le_bot_iff, Subgroup.map_le_iff_le_comap]
  refine sSup_le fun N hN n hn => ?_
  have hnorm : (N.map (⊤ : Subgroup Y).subtype).Normal :=
    hN.1.map _ (fun y => ⟨⟨y, trivial⟩, rfl⟩)
  have hcard : Nat.Coprime 3 (Nat.card (N.map (⊤ : Subgroup Y).subtype)) := by
    rw [Subgroup.card_map_of_injective (⊤ : Subgroup Y).subtype_injective]
    exact hN.2
  have hle : N.map (⊤ : Subgroup Y).subtype ≤ GLAPPrimeCore 3 Y :=
    le_sSup ⟨hnorm, hcard⟩
  rw [hcore] at hle
  exact hle ⟨n, hn, rfl⟩

end CFSG.HardMathSupport.Solomon.LocalBalance.Lemma53Ns

namespace CFSG.LocalAnalysis.GLTheoremB.MovingAround.Inputs2711
open CFSG.Open
variable {X : Type} [Group X] [Finite X] {p : ℕ}

omit [Finite X] in
public theorem exists_glaPComponent_of_ne_bot {Y : Subgroup X} (h : GLAPLayer p Y ≠ ⊥) :
    ∃ J : Subgroup X, GLAPComponent p Y J := by
  by_contra hne
  push Not at hne
  exact h (sSup_eq_bot.2 fun J hJ => absurd hJ (hne J))

end CFSG.LocalAnalysis.GLTheoremB.MovingAround.Inputs2711

namespace CFSG.LocalAnalysis.GLTheoremA.P55
open CFSG.Open
open scoped commutatorElement Pointwise
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem le_glaPPrimeCoreOf_of_normalized {p : ℕ} {A N : Subgroup G} (hNA : N ≤ A)
    (hn : A ≤ Subgroup.normalizer (N : Set G)) (hc : Nat.Coprime p (Nat.card N)) :
    N ≤ GLAPPrimeCoreOf p A := by
  have hnorm : (N.subgroupOf A).Normal := (Subgroup.normal_subgroupOf_iff_le_normalizer hNA).2 hn
  have hcard : Nat.card (N.subgroupOf A) = Nat.card N :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hNA).toEquiv
  have h1 : N.subgroupOf A ≤ GLAPPrimeCore p ↥A := le_sSup ⟨hnorm, hcard ▸ hc⟩
  have h2 := Subgroup.map_mono (f := A.subtype) h1
  rwa [Subgroup.map_subgroupOf_eq_of_le hNA] at h2

end CFSG.LocalAnalysis.GLTheoremA.P55

namespace CFSG.HardMathSupport.Solomon.LocalBalance.Lemma55Ns
open CFSG.Open
open scoped commutatorElement
variable {G : Type*} [Group G]

public theorem t3_core_normal (p : ℕ) (X : Subgroup G) :
    ((GLAPPrimeCoreOf p X).subgroupOf X).Normal := by
  have h : (GLAPPrimeCoreOf p X).subgroupOf X = GLAPPrimeCore p ↥X :=
    Subgroup.comap_map_eq_self_of_injective X.subtype_injective _
  rw [h]
  infer_instance

end CFSG.HardMathSupport.Solomon.LocalBalance.Lemma55Ns

namespace CFSG.HardMathSupport.Solomon.UniquenessMaximal
open CFSG.Open
open scoped commutatorElement Pointwise
variable {G : Type} [Group G] [Finite G]

end CFSG.HardMathSupport.Solomon.UniquenessMaximal

namespace CFSG.HardMathSupport.Solomon.UniquenessMaximal
open CFSG.Open
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem le_glaPPrimeCoreOf {p : ℕ} {A N : Subgroup G} (hNA : N ≤ A)
    (hn : ∀ a ∈ A, ∀ n ∈ N, a * n * a⁻¹ ∈ N) (hc : Nat.Coprime p (Nat.card N)) :
    N ≤ GLAPPrimeCoreOf p A := by
  have hnorm : (N.subgroupOf A).Normal := by
    refine ⟨fun n hn' a => ?_⟩
    exact hn a a.2 n hn'
  have hcard : Nat.card (N.subgroupOf A) = Nat.card N :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hNA).toEquiv
  have h1 : N.subgroupOf A ≤ GLAPPrimeCore p ↥A := le_sSup ⟨hnorm, hcard ▸ hc⟩
  have h2 := Subgroup.map_mono (f := A.subtype) h1
  rwa [Subgroup.map_subgroupOf_eq_of_le hNA] at h2

end CFSG.HardMathSupport.Solomon.UniquenessMaximal

namespace CFSG.HardMathSupport.Solomon.Coordinator
open CFSG.Open
open scoped commutatorElement
variable {Y : Type*} [Group Y]

public theorem i25_layer_le (H : Subgroup Y) : GLALayer H ≤ H :=
  sSup_le fun _ hK => hK.1

end CFSG.HardMathSupport.Solomon.Coordinator

namespace CFSG.LocalAnalysis.GLTheoremB.MovingAround
open CFSG.Open
open scoped MatrixGroups Pointwise
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem mk_eq_mk_iff_mem {p : ℕ} {C : Subgroup G} {c d : G} (hc : c ∈ C) (hd : d ∈ C) :
    QuotientGroup.mk' (GLAPPrimeCore p ↥C) (⟨c, hc⟩ : ↥C) =
      QuotientGroup.mk' (GLAPPrimeCore p ↥C) ⟨d, hd⟩ ↔ c⁻¹ * d ∈ GLAPPrimeCoreOf p C := by
  have hcd : c⁻¹ * d ∈ C := C.mul_mem (C.inv_mem hc) hd
  have e : (⟨c, hc⟩ : ↥C)⁻¹ * ⟨d, hd⟩ = ⟨c⁻¹ * d, hcd⟩ := Subtype.ext (by simp)
  rw [GLTheoremA.chev_mem_glaPPrimeCoreOf_iff hcd, ← e, QuotientGroup.mk'_apply, QuotientGroup.mk'_apply,
    QuotientGroup.eq]

end CFSG.LocalAnalysis.GLTheoremB.MovingAround

namespace CFSG.LocalAnalysis.GLTheoremA.I137Tr
open CFSG.Open
open scoped commutatorElement
variable {G : Type} [Group G]

public theorem _root_.CFSG.LocalAnalysis.GLTheoremA.H81.mem_glaPPrimeCoreOf_iff' {p : ℕ} {J : Subgroup G} {g : G} :
    g ∈ GLAPPrimeCoreOf p J ↔ ∃ h ∈ GLAPPrimeCore p ↥J, (h : G) = g := by
  unfold GLAPPrimeCoreOf
  simp [Subgroup.mem_map]

end CFSG.LocalAnalysis.GLTheoremA.I137Tr

namespace CFSG.HardMathSupport.Solomon.Coordinator
open CFSG.Open

public theorem _root_.CFSG.LocalAnalysis.GLTheoremA.SFM5.isPGroup_center_of_glaPPrimeCore_eq_bot {Y : Type} [Group Y] [Finite Y]
    (hO : GLAPPrimeCore 3 Y = ⊥) : IsPGroup 3 (Subgroup.center Y) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rw [IsPGroup.iff_orderOf]
  rintro ⟨z, hz⟩
  have key : ∃ k : ℕ, orderOf z = 3 ^ k := by
    obtain ⟨k, m, hm, hmk⟩ := Nat.exists_eq_pow_mul_and_not_dvd
      (orderOf_pos z).ne' 3 (by norm_num)
    set w : Y := z ^ 3 ^ k with hw
    have hord : orderOf w = m := by
      have hg : Nat.gcd (orderOf z) (3 ^ k) = 3 ^ k :=
        Nat.gcd_eq_right (by rw [hmk]; exact Dvd.intro m rfl)
      rw [hw, orderOf_pow' _ (pow_ne_zero k (by norm_num)), hg]
      conv_lhs => rw [hmk]
      exact Nat.mul_div_cancel_left m (pow_pos (by norm_num) k)
    have hwc : w ∈ Subgroup.center Y := Subgroup.pow_mem _ hz _
    have hN : (Subgroup.zpowers w).Normal := by
      refine ⟨fun n hn g => ?_⟩
      obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.1 hn
      have hcomm : ∀ g : Y, g * w = w * g := Subgroup.mem_center_iff.1 hwc
      have : g * w ^ j * g⁻¹ = w ^ j := by
        have h1 : g * w ^ j = w ^ j * g := (Commute.zpow_right (hcomm g : Commute g w) j).eq
        rw [h1, mul_inv_cancel_right]
      rw [this]
      exact Subgroup.zpow_mem_zpowers w j
    have hcop : Nat.Coprime 3 (Nat.card (Subgroup.zpowers w)) := by
      rw [Nat.card_zpowers, hord]
      exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 hm
    have hle : Subgroup.zpowers w ≤ GLAPPrimeCore 3 Y := le_sSup ⟨hN, hcop⟩
    rw [hO] at hle
    have hw1 : w = 1 := Subgroup.mem_bot.1 (hle (Subgroup.mem_zpowers w))
    have hm1 : m = 1 := by rw [← hord, hw1, orderOf_one]
    exact ⟨k, by rw [hmk, hm1, mul_one]⟩
  obtain ⟨k, hk⟩ := key
  exact ⟨k, by rw [← Subgroup.orderOf_coe]; exact hk⟩

end CFSG.HardMathSupport.Solomon.Coordinator

namespace CFSG.LocalAnalysis.GLTheoremA.S9
open CFSG.Open
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem lemma93_mem_core_iff {p : ℕ} {I : Subgroup G} {y : G} (hy : y ∈ I) :
    (⟨y, hy⟩ : ↥I) ∈ GLAPPrimeCore p ↥I ↔ y ∈ GLAPPrimeCoreOf p I := by
  constructor
  · intro h
    exact ⟨⟨y, hy⟩, h, rfl⟩
  · rintro ⟨z, hz, hzy⟩
    have : z = ⟨y, hy⟩ := Subtype.ext hzy
    rw [← this]
    exact hz

end CFSG.LocalAnalysis.GLTheoremA.S9
