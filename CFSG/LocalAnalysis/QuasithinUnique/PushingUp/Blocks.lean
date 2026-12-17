module

public import CFSG.LocalAnalysis.QuasithinUnique.Defs
public import CFSG.Foundations.Basic

public section

namespace CFSG.QuasithinUnique

open CFSG.Open

variable {G : Type*} [Group G]

@[expose] def blockQ (L : Subgroup G) : Subgroup G := pCoreOf 2 L

@[expose] def blockU (L : Subgroup G) : Subgroup G := ⁅blockQ L, L⁆

@[expose] def blockZ (L : Subgroup G) : Subgroup G :=
  blockU L ⊓ Subgroup.centralizer (L : Set G)

@[expose] def IsShort2 (L : Subgroup G) : Prop :=
  (∀ (N : Subgroup L) [N.Normal], IsPGroup 2 (L ⧸ N) → N = ⊤) ∧
  CharTwo L ∧
  (blockU L ≤ blockQ L ⊓ Subgroup.centralizer (blockQ L : Set G) ∧
    ∀ x ∈ blockU L, x ^ 2 = 1) ∧
  (CFSG.IsQuasisimple (L ⧸ CFSG.pCore 2 L) ∨ Nat.card (L ⧸ CFSG.pCore 2 L) = 3) ∧
  (blockZ L < blockU L ∧
    ∀ W : Subgroup G, blockZ L ≤ W → W ≤ blockU L → L ≤ Subgroup.normalizer (W : Set G) →
      W = blockZ L ∨ W = blockU L)

@[expose] def IsBlock2 (X L : Subgroup G) : Prop :=
  IsShort2 L ∧ L ≤ X ∧ (L.subgroupOf X).IsSubnormal

@[expose] def IsLin2Type (L : Subgroup G) (n : ℕ) : Prop :=
  ∃ (F : Type) (_ : Field F) (_ : Fintype F), Fintype.card F = 2 ^ n ∧
    ∃ α : L →* Matrix.SpecialLinearGroup (Fin 2) F,
      Function.Surjective α ∧ α.ker = CFSG.pCore 2 L ∧
    ∃ β : blockU L →* Multiplicative (Fin 2 → F),
      Function.Surjective β ∧ β.ker = (blockZ L).subgroupOf (blockU L) ∧
      ∀ ℓ : L, ∀ u v : blockU L, (v : G) = ℓ * u * ℓ⁻¹ →
        Multiplicative.toAdd (β v) =
          (α ℓ : Matrix (Fin 2) (Fin 2) F).mulVec (Multiplicative.toAdd (β u))

@[expose] def evenWeight (m : ℕ) : AddSubgroup (Fin m → ZMod 2) :=
  (AddMonoidHom.mk' (fun x : Fin m → ZMod 2 => ∑ i, x i)
    (fun _ _ => Finset.sum_add_distrib)).ker

@[expose] def IsAltType (L : Subgroup G) (m : ℕ) : Prop :=
  ∃ α : L →* alternatingGroup (Fin m),
    Function.Surjective α ∧ α.ker = CFSG.pCore 2 L ∧
  ∃ β : blockU L →* Multiplicative (evenWeight m),
    Function.Surjective β ∧ β.ker = (blockZ L).subgroupOf (blockU L) ∧
    ∀ ℓ : L, ∀ u v : blockU L, (v : G) = ℓ * u * ℓ⁻¹ → ∀ i : Fin m,
      ((Multiplicative.toAdd (β v) : evenWeight m) : Fin m → ZMod 2) i =
        ((Multiplicative.toAdd (β u) : evenWeight m) : Fin m → ZMod 2)
          ((α ℓ : Equiv.Perm (Fin m))⁻¹ i)

@[expose] def IsChi0Block (X L : Subgroup G) : Prop :=
  IsBlock2 X L ∧ ((∃ n : ℕ, 1 < n ∧ IsLin2Type L n) ∨ IsAltType L 3 ∨ IsAltType L 5)

end CFSG.QuasithinUnique

end

namespace CFSG.Quasithin.H13.Ch4.G2Ru
open CFSG.QuasithinUnique
open scoped commutatorElement
variable {G : Type*} [Group G] {B : Subgroup G}

public theorem _root_.CFSG.QuasithinUnique.Setup.Campbell.blockQ_le_self (B : Subgroup G) : blockQ B ≤ B := by
  rintro _ ⟨x, -, rfl⟩
  exact x.2

end CFSG.Quasithin.H13.Ch4.G2Ru

namespace CFSG.Quasithin.H13.A6
open CFSG.QuasithinUnique
open scoped commutatorElement

public theorem sum_zero_of_mem_ev {r : Fin 6 → ZMod 2} (hr : r ∈ evenWeight 6) : ∑ i, r i = 0 := by
  simpa [evenWeight] using hr

end CFSG.Quasithin.H13.A6

namespace CFSG.Quasithin.H13.A6
open CFSG.QuasithinUnique
open scoped commutatorElement

public theorem mem_ev_of_sum_zero {r : Fin 6 → ZMod 2} (hr : ∑ i, r i = 0) : r ∈ evenWeight 6 := by
  simpa [evenWeight] using hr

end CFSG.Quasithin.H13.A6

namespace CFSG.Quasithin.H13.S126BL

public theorem _root_.CFSG.Quasithin.zb_card_evenWeight_three : Nat.card (CFSG.QuasithinUnique.evenWeight 3) = 4 := by
  classical
  have h : Nat.card (CFSG.QuasithinUnique.evenWeight 3) =
      Nat.card {x : Fin 3 → ZMod 2 // ∑ i, x i = 0} := by
    apply Nat.card_congr
    exact Equiv.subtypeEquivRight
      (fun x => by simp [CFSG.QuasithinUnique.evenWeight, AddMonoidHom.mem_ker])
  rw [h, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

end CFSG.Quasithin.H13.S126BL

namespace CFSG.Quasithin.C126.A5
open CFSG.QuasithinUnique
set_option linter.unusedSectionVars false

public theorem _root_.CFSG.Quasithin.C116Two.alt3_card_mult : Nat.card (Multiplicative (evenWeight 3)) = 4 := by
  have h1 : Nat.card (evenWeight 3) = Nat.card {x : Fin 3 → ZMod 2 // ∑ i, x i = 0} :=
    Nat.card_congr (Equiv.refl _)
  have h2 : Nat.card {x : Fin 3 → ZMod 2 // ∑ i, x i = 0} = 4 := by
    rw [Nat.card_eq_fintype_card]
    decide
  rw [← h2, ← h1]
  exact Nat.card_congr (Equiv.refl _)

end CFSG.Quasithin.C126.A5

namespace CFSG.ASVolI
open scoped Pointwise commutatorElement
open CFSG.QuasithinUnique

public theorem shultE67_altcard {G : Type} [Group G] {L : Subgroup G} {m : ℕ}
    (h : IsAltType L m) :
    Nat.card (↥L ⧸ CFSG.pCore 2 ↥L) = Nat.card (alternatingGroup (Fin m)) := by
  obtain ⟨α, hα, hker, -⟩ := h
  rw [← hker]
  exact Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective α hα).toEquiv

end CFSG.ASVolI

namespace CFSG.Quasithin.ASInputs.C113
open CFSG.QuasithinUnique
open scoped commutatorElement
variable {G : Type} [Group G] {L : Subgroup G}

public theorem _root_.CFSG.Quasithin.H13.Omega4.blockU_mul_self (hL : IsShort2 L) {u : G} (hu : u ∈ blockU L) : u * u = 1 := by
  have := hL.2.2.1.2 u hu
  rwa [pow_two] at this

end CFSG.Quasithin.ASInputs.C113

namespace CFSG.CGT.Foote82.TheoremG
open CFSG.QuasithinUnique
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem mem_blockQ_of_mem_pCore {J : Subgroup G} {j : ↥J} (hj : j ∈ CFSG.pCore 2 ↥J) :
    (j : G) ∈ blockQ J :=
  Subgroup.mem_map.mpr ⟨j, hj, rfl⟩

end CFSG.CGT.Foote82.TheoremG

namespace CFSG.QuasithinUnique.AppC
open CFSG.Open
open CFSG.QuasithinUnique
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G] {L : Subgroup G}

omit [Finite G] in
public theorem _root_.CFSG.Quasithin.ModA5.mem_pCore_iff_mem_blockQ' (x : ↥L) : x ∈ CFSG.pCore 2 L ↔ (x : G) ∈ blockQ L := by
  show x ∈ CFSG.pCore 2 L ↔ (x : G) ∈ pCoreOf 2 L
  unfold pCoreOf
  exact (Subgroup.mem_map_iff_mem L.subtype_injective).symm

end CFSG.QuasithinUnique.AppC

namespace CFSG.QuasithinUnique.A5.G3
open CFSG.Open
open CFSG.QuasithinUnique
variable {G : Type} [Group G] [Finite G] {L : Subgroup G}

omit [Finite G] in
public theorem card_blockQ_eq (L : Subgroup G) :
    Nat.card ↥(blockQ L) = Nat.card ↥(CFSG.pCore 2 ↥L) := by
  unfold blockQ pCoreOf
  rw [Subgroup.card_map_of_injective L.subtype_injective]

end CFSG.QuasithinUnique.A5.G3

namespace CFSG.AGLEmbeddingD2.GN
open CFSG.QuasithinUnique
variable {N : ℕ}

public theorem _root_.CFSG.Quasithin.C124.mem_evenWeight_iff' {x : Fin N → ZMod 2} : x ∈ evenWeight N ↔ ∑ i, x i = 0 := by
  simp [evenWeight]

end CFSG.AGLEmbeddingD2.GN

namespace CFSG.Quasithin.H13.Sec77
open CFSG.QuasithinUnique
open scoped commutatorElement Matrix
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem card_quot_of_isAltType_three {K : Subgroup G} (h : IsAltType K 3) :
    Nat.card (↥K ⧸ CFSG.pCore 2 ↥K) = 3 := by
  obtain ⟨α, hαs, hαk, -⟩ := h
  rw [← hαk, Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective α hαs).toEquiv,
    Nat.card_eq_fintype_card, card_alternatingGroup]
  decide

end CFSG.Quasithin.H13.Sec77

namespace CFSG.Quasithin.H13.A5
open CFSG.QuasithinUnique
variable {G : Type} [Group G] [Finite G]

public theorem isSolvable_of_isAltType_three {L : Subgroup G} (h : IsAltType L 3) :
    Group.IsSolvable ↥L := by
  obtain ⟨α, hαs, hαk, -⟩ := h
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h3 : Group.IsSolvable (Equiv.Perm (Fin 3)) := Equiv.Perm.isSolvable (by simp)
  have hA : Group.IsSolvable ↥(alternatingGroup (Fin 3)) := inferInstance
  have hO : Group.IsSolvable ↥(CFSG.pCore 2 ↥L) := by
    have : Group.IsNilpotent ↥(CFSG.pCore 2 ↥L) :=
      (CFSG.pCore_isPGroup (p := 2) (G := ↥L)).isNilpotent
    infer_instance
  refine Group.isSolvable_of_ker_le_range (CFSG.pCore 2 ↥L).subtype α ?_
  rw [hαk, Subgroup.range_subtype]

end CFSG.Quasithin.H13.A5

namespace CFSG.Quasithin.Vol2.Ch10.SecB.C11AmS
open CFSG.QuasithinUnique
open scoped commutatorElement
variable {G : Type} [Group G]

public theorem mem_blockQ_iff {X : Subgroup G} (x : X) :
    (x : G) ∈ blockQ X ↔ x ∈ CFSG.pCore 2 ↥X := by
  constructor
  · rintro ⟨y, hy, hyx⟩
    have : y = x := Subtype.ext hyx
    subst this
    assumption
  · intro hx
    exact ⟨x, by assumption, rfl⟩

end CFSG.Quasithin.Vol2.Ch10.SecB.C11AmS

namespace CFSG.Quasithin
open CFSG.QuasithinUnique
open scoped Pointwise commutatorElement
variable {G : Type} [Group G]

public theorem zb_exists_orderOf_three [Finite G] {K : Subgroup G} (h : IsAltType K 3) :
    ∃ b ∈ K, orderOf b = 3 := by
  obtain ⟨α₃, hs, -⟩ := h
  have hdvd := Subgroup.card_dvd_of_surjective hs
  have hcard : Nat.card (alternatingGroup (Fin 3)) = 3 := by
    rw [Nat.card_eq_fintype_card, card_alternatingGroup, Fintype.card_fin]
    decide
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨b₀, hb₀⟩ := exists_prime_orderOf_dvd_card' 3 (hcard ▸ hdvd)
  exact ⟨(b₀ : G), b₀.2, by rw [Subgroup.orderOf_coe, hb₀]⟩

end CFSG.Quasithin

namespace CFSG.Quasithin.Vol2.Ch10.SecC.C10KH
open CFSG.QuasithinUnique
open scoped commutatorElement IsMulCommutative Pointwise
variable {G : Type} [Group G]

public theorem _root_.CFSG.Quasithin.H13.le_normalizer_blockZ' (J : Subgroup G) :
    J ≤ Subgroup.normalizer ((blockZ J : Subgroup G) : Set G) := by
  intro g hg
  refine Subgroup.centralizer_le_normalizer _ ?_
  rw [Subgroup.mem_centralizer_iff]
  intro z hz
  exact (Subgroup.mem_centralizer_iff.1 hz.2 g hg).symm

end CFSG.Quasithin.Vol2.Ch10.SecC.C10KH

namespace CFSG.Quasithin.Vol2.Ch10.SecC.C10KH
open CFSG.QuasithinUnique
open scoped commutatorElement IsMulCommutative Pointwise
variable {G : Type} [Group G]

public theorem _root_.CFSG.Quasithin.s151v_blockZ_le_blockU (J : Subgroup G) : blockZ J ≤ blockU J := inf_le_left

end CFSG.Quasithin.Vol2.Ch10.SecC.C10KH

namespace CFSG.HardMathSupport.Curtis.Proving
open CFSG.QuasithinUnique
open scoped commutatorElement
variable {G : Type} [Group G]

public theorem _root_.CFSG.Quasithin.s151v_blockU_le_blockQ {L : Subgroup G} (hL : IsShort2 L) : blockU L ≤ blockQ L :=
  fun _ hx => (Subgroup.mem_inf.1 (hL.2.2.1.1 hx)).1

end CFSG.HardMathSupport.Curtis.Proving

namespace CFSG.Quasithin.H13.HatR
open CFSG.QuasithinUnique
open scoped IsMulCommutative
variable {G : Type} [Group G]

public theorem _root_.CFSG.QuasithinUnique.AppC.blockU_comm_blockU {L : Subgroup G} (hL : IsShort2 L) {a b : G} (ha : a ∈ blockU L)
    (hb : b ∈ blockU L) : a * b = b * a :=
  Subgroup.mem_centralizer_iff.mp (hL.2.2.1.1 hb).2 a (hL.2.2.1.1 ha).1

end CFSG.Quasithin.H13.HatR

namespace CFSG.QuasithinUnique.A5.S2

public theorem _root_.CFSG.QuasithinUnique.A5.Kc3L3.add_self_evenWeight (w : evenWeight 5) : w + w = 0 := by
  ext i
  show w.1 i + w.1 i = 0
  generalize w.1 i = a
  revert a
  decide

end CFSG.QuasithinUnique.A5.S2

namespace CFSG.Quasithin.E6
open CFSG.QuasithinUnique
variable {G : Type} [Group G]

public theorem card_quot_eq_sixty_of_altType {L : Subgroup G} (h5 : IsAltType L 5) :
    Nat.card (↥L ⧸ CFSG.pCore 2 ↥L) = 60 := by
  obtain ⟨α, hαs, hαk, -⟩ := h5
  rw [← hαk, Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective α hαs).toEquiv,
    Nat.card_eq_fintype_card]
  decide

end CFSG.Quasithin.E6

namespace CFSG.GH74.QTGen4
open CFSG.Open

public theorem _root_.CFSG.GH74.QTGen4.U42.VertexGen4.isCharP_of_charTwo {G : Type} [Group G] {H : Subgroup G}
    (h : CFSG.QuasithinUnique.CharTwo H) : CFSG.IsCharacteristicP 2 ↥H := by
  intro x hx
  have hx' : (x : G) ∈ H ⊓ Subgroup.centralizer (pCoreOf 2 H : Set G) := by
    refine ⟨x.2, Subgroup.mem_centralizer_iff.2 fun z hz => ?_⟩
    obtain ⟨y, hy, rfl⟩ := hz
    have := Subgroup.mem_centralizer_iff.1 hx y (by assumption)
    exact congrArg Subtype.val this
  obtain ⟨y, hy, hyx⟩ := h hx'
  have : y = x := Subtype.ext hyx
  exact this ▸ hy

end CFSG.GH74.QTGen4

namespace CFSG.HardMathSupport.Curtis.Proving
open CFSG.QuasithinUnique
open scoped commutatorElement
variable {G : Type} [Group G]

public theorem _root_.CFSG.Quasithin.H13.A7Blk.sq_blockU {L : Subgroup G} (hL : IsShort2 L) {x : G} (hx : x ∈ blockU L) : x ^ 2 = 1 :=
  hL.2.2.1.2 x hx

end CFSG.HardMathSupport.Curtis.Proving

namespace CFSG.Quasithin.SBc9
open CFSG.QuasithinUnique

public theorem mem_evenWeight_six {x : Fin 6 → ZMod 2} : x ∈ evenWeight 6 ↔ ∑ i, x i = 0 :=
  Iff.rfl

end CFSG.Quasithin.SBc9

namespace CFSG.HardMathSupport.Cooperstein.Coordinator.EightFive
open CFSG.QuasithinUnique
variable {m : ℕ}

public theorem sum_evenWeight (x : evenWeight m) : ∑ i, (x : Fin m → ZMod 2) i = 0 := by
  have h := x.2
  simpa [evenWeight] using h

end CFSG.HardMathSupport.Cooperstein.Coordinator.EightFive

namespace CFSG.Quasithin.ModC
open CFSG.QuasithinUnique
open scoped commutatorElement IsMulCommutative
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem isMulCommutative_blockU {K : Subgroup G} (hshort : IsShort2 K) :
    IsMulCommutative ↥(blockU K) := by
  have hUQ : blockU K ≤ blockQ K ⊓ Subgroup.centralizer (blockQ K : Set G) := hshort.2.2.1.1
  have hUQ' : blockU K ≤ blockQ K := hUQ.trans inf_le_left
  have hcomm' : ∀ a ∈ blockU K, ∀ b ∈ blockU K, a * b = b * a := fun a ha b hb =>
    ((Subgroup.mem_centralizer_iff.mp (hUQ ha).2) b (hUQ' hb)).symm
  exact ⟨⟨fun a b => Subtype.ext (hcomm' a a.2 b b.2)⟩⟩

end CFSG.Quasithin.ModC

namespace CFSG.CGT.Foote82
open CFSG.QuasithinUnique
variable {G : Type} [Group G] [Finite G] {K : Subgroup G}

omit [Finite G] in
public theorem _root_.CFSG.Quasithin.H13.conj_mem_blockU_ch6 {k g : G} (hk : k ∈ K) (hg : g ∈ blockU K) :
    k * g * k⁻¹ ∈ blockU K :=
  (Subgroup.mem_normalizer_iff.mp (Subgroup.normalizer_commutator_ge_right (blockQ K) K hk) g).mp hg

end CFSG.CGT.Foote82

namespace CFSG.CGT.Foote82.Faithful

end CFSG.CGT.Foote82.Faithful

namespace CFSG.RankThree.PartTwo.Sec19.Item194Proof
open CFSG
open scoped commutatorElement

public theorem _root_.CFSG.Quasithin.C126.c126_isQuasisimple_of_open {Q : Type*} [Group Q] (h : CFSG.Open.IsQuasisimple Q) :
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

end CFSG.RankThree.PartTwo.Sec19.Item194Proof

namespace CFSG.Quasithin.H13.A6
open CFSG.QuasithinUnique

public theorem _root_.CFSG.Quasithin.H13.A6Coc.sum_eq_zero_of_mem (x : ↥(evenWeight 6)) : ∑ i, (x : Fin 6 → ZMod 2) i = 0 := by
  have := x.2
  simpa [evenWeight] using this

end CFSG.Quasithin.H13.A6

namespace CFSG.RankThree.PartTwo.Sec19.SolSeven
open CFSG
open CFSG.QuasithinUnique
open scoped commutatorElement
variable {G : Type} [Group G]

public theorem _root_.CFSG.CGT.Foote82.TildeULin.conj_mem_blockU_of_mem {X : Subgroup G} {x : G} (hx : x ∈ X) {w : G} (hw : w ∈ blockU X) :
    x * w * x⁻¹ ∈ blockU X :=
  (Subgroup.mem_normalizer_iff.mp (Subgroup.normalizer_commutator_ge_right (blockQ X) X hx) w).mp
    hw

end CFSG.RankThree.PartTwo.Sec19.SolSeven

namespace CFSG.Quasithin.H13.A6
open CFSG.QuasithinUnique

public theorem ew_add_self (x : ↥(evenWeight 6)) : x + x = 0 :=
  Subtype.ext (w6_add_self (x : Fin 6 → ZMod 2))

end CFSG.Quasithin.H13.A6

namespace CFSG.QuasithinUnique.C56
open Subgroup
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G] {L : Subgroup G}

omit [Finite G] in
public theorem blockU_ne_bot (hL : IsShort2 L) : blockU L ≠ ⊥ := by
  intro h
  have := hL.2.2.2.2.1
  rw [h] at this
  exact not_lt_bot this

end CFSG.QuasithinUnique.C56

namespace CFSG.Quasithin.H13.Ch4.NoJ4
open CFSG.QuasithinUnique
variable {A : Type*} {B : Type*} [Group A] [Group B]

public theorem blockQ_map (f : A →* B) (hf : Function.Injective f) (X : Subgroup A) :
    (blockQ X).map f = blockQ (X.map f) := by
  have h := CFSG.pCore_map_iso 2 (X.equivMapOfInjective f hf)
  simp only [blockQ, CFSG.Open.pCoreOf]
  rw [← h, Subgroup.map_map, Subgroup.map_map]
  rfl

end CFSG.Quasithin.H13.Ch4.NoJ4

namespace CFSG.HardMathSupport.Curtis.Proving
open CFSG.QuasithinUnique
open CFSG.Open
open scoped commutatorElement
variable {G : Type} [Group G]

public theorem blockU_le_L (L : Subgroup G) : blockU L ≤ L := by
  have hQL : blockQ L ≤ L := by
    intro q hq
    unfold blockQ pCoreOf at hq
    obtain ⟨y, _, rfl⟩ := Subgroup.mem_map.mp hq
    exact y.2
  unfold blockU
  rw [Subgroup.commutator_le]
  intro q hq x hx
  rw [commutatorElement_def]
  exact L.mul_mem (L.mul_mem (L.mul_mem (hQL hq) hx) (L.inv_mem (hQL hq))) (L.inv_mem hx)

end CFSG.HardMathSupport.Curtis.Proving

namespace CFSG.HardMathSupport.Curtis.Proving
open CFSG.QuasithinUnique
open scoped commutatorElement
variable {G : Type*} [Group G]

public theorem blockQ_eq_map (L : Subgroup G) : blockQ L = (CFSG.pCore 2 L).map L.subtype := by
  unfold blockQ CFSG.Open.pCoreOf
  with_reducible rfl

end CFSG.HardMathSupport.Curtis.Proving

namespace CFSG.Quasithin.C48
open CFSG.QuasithinUnique
variable {G : Type} [Group G] [Finite G] {L : Subgroup G}

omit [Finite G] in
public theorem _root_.CFSG.Quasithin.C1GN.le_normalizer_blockU' (L : Subgroup G) :
    L ≤ Subgroup.normalizer (blockU L : Set G) :=
  le_sup_right.trans (ProperTwoGeneratedCore.LocalCriterionProperHull.properHull_commutator_normalized (blockQ L) L)

end CFSG.Quasithin.C48

namespace CFSG.Quasithin.ASInputs.C113
open CFSG.QuasithinUnique
open scoped commutatorElement
variable {G : Type} [Group G]

public theorem commutator_mem_blockU {L : Subgroup G} {p l : G} (hp : p ∈ blockQ L) (hl : l ∈ L) :
    p * l * p⁻¹ * l⁻¹ ∈ blockU L := by
  have := Subgroup.commutator_mem_commutator hp hl
  rwa [commutatorElement_def] at this

end CFSG.Quasithin.ASInputs.C113

namespace CFSG.Quasithin.H13.Ch4.G2Ru
open CFSG.QuasithinUnique
open scoped commutatorElement
variable {G : Type*} [Group G] {B : Subgroup G}

public theorem blockU_le_blockQ (hB : IsShort2 B) : blockU B ≤ blockQ B := fun _ hx =>
  (hB.2.2.1.1 hx).1

end CFSG.Quasithin.H13.Ch4.G2Ru

namespace CFSG.QuasithinUnique.C56
open CFSG.Open
open Subgroup
open scoped commutatorElement MatrixGroups LinearAlgebra.Projectivization Pointwise
variable {G : Type} [Group G]

public theorem blockQ_eq_map (L : Subgroup G) : blockQ L = (CFSG.pCore 2 ↥L).map L.subtype := by
  unfold blockQ pCoreOf
  with_reducible rfl

end CFSG.QuasithinUnique.C56

namespace CFSG.Quasithin.H13.Ch4.G2Ru
open CFSG.QuasithinUnique
open scoped commutatorElement
variable {G : Type*} [Group G] {B : Subgroup G}

public theorem blockZ_le_blockU (B : Subgroup G) : blockZ B ≤ blockU B := inf_le_left

end CFSG.Quasithin.H13.Ch4.G2Ru
