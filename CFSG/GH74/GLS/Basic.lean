module

public import CFSG.GH74.Defs
public import CFSG.GroupTheory.ABGLocalTools.Basic
public import CFSG.LocalAnalysis.ComponentClassification.UnbalancingLocalKGroup

public section

namespace CFSG.GH74.GLS

open Subgroup Blueprint Assembly.LowTwoRank
open scoped commutatorElement

@[expose] def IsKGroupNative (X : Type) [Group X] : Prop := SectionRank.IsKGroupCat X

@[expose] def IsKProperSimple (G : Type) [Group G] : Prop :=
  IsSimpleGroup G ∧ (∃ a b : G, a * b ≠ b * a) ∧ Assembly.KProper Blueprint.Catalog G

theorem isKGroupNative_of_kProper {G : Type} [Group G] [Finite G]
    (hK : Assembly.KProper Blueprint.Catalog G) {H : Subgroup G} (hH : H ≠ ⊤) :
    IsKGroupNative H :=
  ComponentClassification.UnbalancingLocal.kGroupOver_of_kProper SectionRank.catalog_of_mulEquiv
    (fun S _ _ _ h => QuasithinUnique.catalog_of_commutative S h)
    hK H hH

theorem kProper_of_forall_isKGroupNative {G : Type} [Group G]
    (h : ∀ H : Subgroup G, H ≠ ⊤ → IsKGroupNative H) : Assembly.KProper Blueprint.Catalog G :=
  CFSG.KCore.KProperAllSimple.kProperNonab SectionRank.catalog_isoInvariant h

theorem kProper_iff_forall_isKGroupNative {G : Type} [Group G] [Finite G] :
    Assembly.KProper Blueprint.Catalog G ↔ ∀ H : Subgroup G, H ≠ ⊤ → IsKGroupNative H :=
  ⟨fun hK _ hH => isKGroupNative_of_kProper hK hH, kProper_of_forall_isKGroupNative⟩

theorem kProper_of_isKGroupNative {G : Type} [Group G] (hG : IsKGroupNative G) :
    Assembly.KProper Blueprint.Catalog G :=
  fun K L _ _ _ hsimple _ => hG K (L.subgroupOf K) hsimple

theorem isKProperSimple_iff {G : Type} [Group G] [Finite G] :
    IsKProperSimple G ↔ IsSimpleGroup G ∧ (∃ a b : G, a * b ≠ b * a) ∧
      ∀ H : Subgroup G, H ≠ ⊤ → IsKGroupNative H :=
  and_congr_right fun _ => and_congr_right fun _ => kProper_iff_forall_isKGroupNative

theorem IsKProperSimple.isKGroupNative_of_ne_top {G : Type} [Group G] [Finite G]
    (hG : IsKProperSimple G) {H : Subgroup G} (hH : H ≠ ⊤) : IsKGroupNative H :=
  isKGroupNative_of_kProper hG.2.2 hH

theorem isKProperSimple_of_isKGroupNative {G : Type} [Group G] (hs : IsSimpleGroup G)
    (hn : ∃ a b : G, a * b ≠ b * a) (hG : IsKGroupNative G) : IsKProperSimple G :=
  ⟨hs, hn, kProper_of_isKGroupNative hG⟩

section Sections

variable {G : Type*} [Group G]

@[expose] def IsCompIn (H K : Subgroup G) : Prop :=
  K ≤ H ∧ IsComponent (K.subgroupOf H)

@[expose] def IsPCompIn (p : ℕ) (H K : Subgroup G) : Prop :=
  K ≤ H ∧ IsPComponent p (K.subgroupOf H)

@[expose] def pPrimeCoreOf (p : ℕ) (K : Subgroup G) : Subgroup G :=
  (pPrimeCore p ↥K).map K.subtype

@[expose] def centralizerSection (K M : Subgroup G) : Subgroup G where
  carrier := {c | c ∈ normalizer (K : Set G) ∧ c ∈ normalizer (M : Set G) ∧
    ∀ k ∈ K, ⁅k, c⁆ ∈ M}
  one_mem' := ⟨one_mem _, one_mem _, fun k _ => by simp⟩
  mul_mem' := by
    rintro c d ⟨hcK, hcM, hc⟩ ⟨hdK, hdM, hd⟩
    refine ⟨mul_mem hcK hdK, mul_mem hcM hdM, fun k hk => ?_⟩
    have h1 : ⁅k, c * d⁆ = ⁅k, c⁆ * (c * ⁅k, d⁆ * c⁻¹) := by
      simp only [commutatorElement_def]; group
    rw [h1]
    exact M.mul_mem (hc k hk) ((mem_normalizer_iff.mp hcM _).mp (hd k hk))
  inv_mem' := by
    rintro c ⟨hcK, hcM, hc⟩
    refine ⟨inv_mem hcK, inv_mem hcM, fun k hk => ?_⟩
    have h1 : ⁅k, c⁻¹⁆ = c⁻¹ * (⁅k, c⁆)⁻¹ * c⁻¹⁻¹ := by
      simp only [commutatorElement_def]; group
    rw [h1]
    exact (mem_normalizer_iff.mp (inv_mem hcM) _).mp (M.inv_mem (hc k hk))

@[expose] def zStar (X : Subgroup G) : Subgroup G :=
  X ⊓ centralizerSection X (pPrimeCoreOf 2 X)

@[expose] def elementsOfOrder (p : ℕ) (X : Type*) [Group X] : Set X := {x | orderOf x = p}

end Sections

@[expose] def oPrimeResidual (p : ℕ) (X : Type*) [Group X] : Subgroup X :=
  Subgroup.closure {x : X | ∃ k : ℕ, x ^ (p ^ k) = 1}

@[expose] def oResidual (p : ℕ) (X : Type*) [Group X] : Subgroup X :=
  Subgroup.closure {x : X | Nat.Coprime (orderOf x) p}

@[expose] def pPrimePCore (p : ℕ) (X : Type*) [Group X] : Subgroup X :=
  (pCore p (X ⧸ pPrimeCore p X)).comap (QuotientGroup.mk' (pPrimeCore p X))

instance pPrimePCore_normal (p : ℕ) (X : Type*) [Group X] : (pPrimePCore p X).Normal := by
  unfold pPrimePCore
  infer_instance

@[expose] def oPrimeResidualOf {G : Type*} [Group G] (p : ℕ) (X : Subgroup G) : Subgroup G :=
  (oPrimeResidual p ↥X).map X.subtype

@[expose] def oPrimePResidual (p : ℕ) (X : Type*) [Group X] : Subgroup X :=
  (oResidual p ↥(oPrimeResidual p X)).map (oPrimeResidual p X).subtype

@[expose] def L2Sub (G : Type) [Group G] (P : Assembly.GroupProp) : Prop :=
  ∀ x : G, orderOf x = 2 → ∀ K : Subgroup (CentralizerBar x), IsComponent K → P ↥K

@[expose] def L2Meets (G : Type) [Group G] (P : Assembly.GroupProp) : Prop :=
  ∃ x : G, orderOf x = 2 ∧ ∃ K : Subgroup (CentralizerBar x), IsComponent K ∧ P ↥K

section Pairs

variable {G : Type*} [Group G]

@[expose] def IsIL2Pair (x : G) (K : Subgroup G) : Prop :=
  orderOf x = 2 ∧ IsPCompIn 2 (centralizer ({x} : Set G)) K

@[expose] def CxK (x : G) (K : Subgroup G) : Subgroup G :=
  centralizer ({x} : Set G) ⊓ centralizerSection K (pPrimeCoreOf 2 K)

@[expose] def NxK (x : G) (K : Subgroup G) : Subgroup G :=
  centralizer ({x} : Set G) ⊓ normalizer (K : Set G)

@[expose] def IsTerminalPair (p : ℕ) (x : G) (K : Subgroup G) : Prop :=
  orderOf x = p ∧ IsCompIn (centralizer ({x} : Set G)) K ∧ p ∣ Nat.card K ∧
    ∀ y : G, orderOf y = p → y ∈ centralizer (K : Set G) →
      IsCompIn (centralizer ({y} : Set G)) K

@[expose] def pLayerOf (p : ℕ) (H : Subgroup G) : Subgroup G :=
  sSup {L | IsPCompIn p H L}

@[expose] def pumpUp (p : ℕ) (K : Subgroup G) (y : G) : Subgroup G :=
  ⨆ g ∈ pLayerOf p (centralizer ({y} : Set G)),
    (pLayerOf p (K ⊓ centralizer ({y} : Set G))).map (MulAut.conj g).toMonoidHom

@[expose] def oBound (p : ℕ) : ℕ := if p = 2 then 3 else 4

@[expose] def IsILo (p : ℕ) (x : G) (K : Subgroup G) : Prop :=
  orderOf x = p ∧ oBound p ≤ pRank p ↥(centralizer ({x} : Set G)) ∧
    IsPCompIn p (centralizer ({x} : Set G)) K

@[expose] def PumpUpLT (p : ℕ) (x : G) (K : Subgroup G) (x' : G) (K' : Subgroup G) : Prop :=
  IsILo p x K ∧ IsILo p x' K' ∧ x' ∈ centralizer ({x} : Set G) ∧
    x' ∈ centralizerSection K (pPrimeCoreOf p K) ∧ IsPCompIn p (pumpUp p K x') K'

@[expose] def LongPumpUp (p : ℕ) (x : G) (K : Subgroup G) (x' : G) (K' : Subgroup G) : Prop :=
  IsILo p x K ∧ Relation.ReflTransGen
    (fun a b : G × Subgroup G => PumpUpLT p a.1 a.2 b.1 b.2) (x, K) (x', K')

@[expose] def IsPTerminal (p : ℕ) (x : G) (K : Subgroup G) : Prop :=
  IsILo p x K ∧
    (∀ (x' : G) (K' : Subgroup G), PumpUpLT p x K x' K' →
      x ∈ normalizer (K' : Set G) ∧
        Nonempty ((↥K' ⧸ pPrimeCore p ↥K') ≃* (↥K ⧸ pPrimeCore p ↥K))) ∧
    (∀ Q : Subgroup G,
      CFSG.ABGLocalTools.IsSylowOf p Q
        (centralizer ({x} : Set G) ⊓ centralizerSection K (pPrimeCoreOf p K)) →
      ∀ (x' : G) (K' : Subgroup G), PumpUpLT p x K x' K' → x' ∈ Q → (∀ q ∈ Q, x' * q = q * x') →
        CFSG.ABGLocalTools.IsSylowOf p Q
          (centralizer ({x'} : Set G) ⊓ centralizerSection K' (pPrimeCoreOf p K')))

@[expose] def IsTwoTerminal (x : G) (K : Subgroup G) : Prop := IsPTerminal 2 x K

@[expose] def IsPRigid (p : ℕ) (x : G) (K : Subgroup G) : Prop :=
  IsILo p x K ∧ ∀ (x' : G) (K' : Subgroup G), LongPumpUp p x K x' K' →
    Nonempty ((↥K' ⧸ pPrimeCore p ↥K') ≃* (↥K ⧸ pPrimeCore p ↥K))

end Pairs

end CFSG.GH74.GLS

end

namespace CFSG.RankThree.Transfer
open CFSG.GH74.GLS
variable {X : Type*} [Group X]

public theorem isPGroup_quotient_of_oResidual_le [Finite X] {p : ℕ} [hp : Fact p.Prime]
    (L : Subgroup X) [L.Normal] (hL : oResidual p X ≤ L) : IsPGroup p (X ⧸ L) := by
  intro q
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨a, m, hm, hord⟩ :=
    Nat.exists_eq_pow_mul_and_not_dvd (orderOf_pos x).ne' p hp.out.one_lt.ne'
  refine ⟨a, ?_⟩
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
  apply hL
  apply Subgroup.subset_closure
  change Nat.Coprime (orderOf (x ^ p ^ a)) p
  rw [orderOf_pow_of_dvd (pow_ne_zero a hp.out.ne_zero) (Dvd.intro _ hord.symm), hord,
    Nat.mul_div_cancel_left m (pow_pos hp.out.pos a)]
  exact (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp.out).mpr hm))

end CFSG.RankThree.Transfer

namespace CFSG.GH74.GLS.Stage2.Local.P34NS
open Subgroup
open CFSG
open CFSG.GH74.GLS
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem le_oPrimeResidualOf_of_isPGroup {N T : Subgroup G} (hTN : T ≤ N) (hT : IsPGroup 2 ↥T) :
    T ≤ oPrimeResidualOf 2 N := by
  intro t ht
  obtain ⟨k, hk⟩ := hT ⟨t, ht⟩
  refine ⟨⟨t, hTN ht⟩, Subgroup.subset_closure ⟨k, ?_⟩, rfl⟩
  apply Subtype.ext
  have := congrArg (fun u : ↥T => (u : G)) hk
  simpa using this

end CFSG.GH74.GLS.Stage2.Local.P34NS

namespace CFSG.GH74.GLS.Stage1.Main
open Subgroup
open CFSG
open CFSG.GH74
variable {G : Type} [Group G] [Finite G]

public theorem sylow_top_of_central {z : G} {S : Subgroup G} (hz : IsCentralInvolution z)
    (hS : CFSG.ABGLocalTools.IsSylowOf 2 S (centralizer ({z} : Set G))) :
    CFSG.ABGLocalTools.IsSylowOf 2 S ⊤ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨_, S', hzS', hzc⟩ := hz
  have hS'le : (S' : Subgroup G) ≤ centralizer ({z} : Set G) := fun s hs =>
    Subgroup.mem_centralizer_singleton_iff.mpr (hzc s hs)
  have hS'G : CFSG.ABGLocalTools.IsSylowOf 2 (S' : Subgroup G) ⊤ := by
    rw [CFSG.ABGLocalTools.isSylowOf_iff]
    refine ⟨le_top, S'.isPGroup, ?_⟩
    rw [Subgroup.relIndex_top_right]
    exact S'.not_dvd_index
  have hS'C := hS'G.of_le hS'le le_top
  have h1 := hS.card_eq
  have h2 := hS'C.card_eq
  have h3 := hS'G.card_eq
  refine CFSG.ABGLocalTools.isSylowOf_of_card le_top ?_
  rw [h1, ← h2, h3]

end CFSG.GH74.GLS.Stage1.Main

namespace CFSG.GH74.GLS.Stage2.Final.Thm6.L2011
open Subgroup
open CFSG
open CFSG.GH74
open CFSG.GH74.GLS
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem pLayerOf_le_H (X : Subgroup G) : pLayerOf 2 X ≤ X := sSup_le fun _ hL => hL.1

end CFSG.GH74.GLS.Stage2.Final.Thm6.L2011

namespace CFSG.GH74.GLS.Stage1.Thm3.Sec7.Leaf

public theorem oPrimeResidual_normal_two (X : Type*) [Group X] : (oPrimeResidual 2 X).Normal := by
  refine ⟨fun n hn g => ?_⟩
  have hle : (oPrimeResidual 2 X).map (MulAut.conj g).toMonoidHom ≤ oPrimeResidual 2 X := by
    unfold oPrimeResidual
    rw [MonoidHom.map_closure]
    apply Subgroup.closure_mono
    rintro _ ⟨x, ⟨k, hk⟩, rfl⟩
    refine ⟨k, ?_⟩
    show (g * x * g⁻¹) ^ (2 ^ k) = 1
    rw [conj_pow, hk]; simp
  exact hle ⟨n, hn, rfl⟩

end CFSG.GH74.GLS.Stage1.Thm3.Sec7.Leaf

namespace CFSG.RankThree.PartTwo.Sec15.SimsBaumann
open CFSG
open CFSG.GH74.GLS

public theorem sbred_exists_pow_mem {Y : Type*} [Group Y] [Finite Y] (y : Y) :
    ∃ a : ℕ, y ^ 2 ^ a ∈ oResidual 2 Y := by
  obtain ⟨a, m, hm, hmn⟩ := Nat.exists_eq_two_pow_mul_odd (orderOf_pos y).ne'
  refine ⟨a, Subgroup.subset_closure ?_⟩
  have hdvd : orderOf (y ^ 2 ^ a) ∣ m :=
    orderOf_dvd_of_pow_eq_one (by rw [← pow_mul, ← hmn, pow_orderOf_eq_one])
  exact Nat.Coprime.coprime_dvd_left hdvd (Nat.coprime_two_right.mpr hm)

end CFSG.RankThree.PartTwo.Sec15.SimsBaumann

namespace CFSG.GH74.GLS.Stage2.Final.LayerFD

public theorem odd_index_oPrimeResidual (Q : Type*) [Group Q] [Finite Q] :
    Odd (oPrimeResidual 2 Q).index := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨P⟩ : Nonempty (Sylow 2 Q) := inferInstance
  have hP : (P : Subgroup Q) ≤ oPrimeResidual 2 Q := by
    intro x hx
    obtain ⟨k, hk⟩ := P.isPGroup ⟨x, hx⟩
    refine Subgroup.subset_closure ⟨k, ?_⟩
    have := congrArg Subtype.val hk
    simpa using this
  have hdvd : (oPrimeResidual 2 Q).index ∣ (P : Subgroup Q).index := Subgroup.index_dvd_of_le hP
  have hnd : ¬ 2 ∣ (P : Subgroup Q).index := P.not_dvd_index
  exact Nat.odd_iff.mpr (Nat.two_dvd_ne_zero.mp (fun h2 => hnd (h2.trans hdvd)))

end CFSG.GH74.GLS.Stage2.Final.LayerFD

namespace CFSG.GH74.GLS.Th2.P72c
open Subgroup
open CFSG
open CFSG.GH74.GLS
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem pPrimeCore_eq_bot_of_pPrimeCoreOf_eq_bot {H : Subgroup G} (h : pPrimeCoreOf 2 H = ⊥) :
    pPrimeCore 2 ↥H = ⊥ := by
  unfold pPrimeCoreOf at h
  exact (Subgroup.map_eq_bot_iff_of_injective _ H.subtype_injective).mp h

end CFSG.GH74.GLS.Th2.P72c

namespace CFSG.SecondGeneration
open Subgroup
open CFSG.GH74.GLS (oPrimeResidual)
variable {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]

omit [Finite G] [Fact p.Prime] in
public theorem _root_.CFSG.GH74.GLS.IVK.oPrimeResidual_normal_gen (p : ℕ) : (oPrimeResidual p G).Normal := by
  refine ⟨?_⟩
  intro x hx y
  change (MulAut.conj y) x ∈
    Subgroup.closure {z : G | ∃ k : ℕ, z ^ (p ^ k) = 1}
  change x ∈ Subgroup.closure {z : G | ∃ k : ℕ, z ^ (p ^ k) = 1} at hx
  induction hx using Subgroup.closure_induction with
  | mem z hz =>
      apply Subgroup.subset_closure
      obtain ⟨k, hk⟩ := hz
      refine ⟨k, ?_⟩
      simpa only [map_pow, map_one] using congrArg (MulAut.conj y) hk
  | one =>
      simpa only [map_one, oPrimeResidual] using
        (Subgroup.one_mem (oPrimeResidual p G))
  | mul a b ha hb ia ib =>
      simpa only [map_mul, oPrimeResidual] using (oPrimeResidual p G).mul_mem ia ib
  | inv a ha ia =>
      simpa only [map_inv, oPrimeResidual] using (oPrimeResidual p G).inv_mem ia

end CFSG.SecondGeneration

namespace CFSG.GH74.GLS.Balance.SolvComp
open Subgroup
open CFSG
open CFSG.GH74.GLS
open scoped MatrixGroups commutatorElement
variable {X : Type} [Group X]

public theorem _root_.CFSG.GH74.GLS.Stage2.Signalizer.Odd87.conj_mem_pPrimeCoreOf_of_mem {C : Subgroup X} {c o : X} (hc : c ∈ C) (ho : o ∈ pPrimeCoreOf 2 C) :
    c * o * c⁻¹ ∈ pPrimeCoreOf 2 C := by
  obtain ⟨o', ho', rfl⟩ := ho
  exact ⟨⟨c, hc⟩ * o' * ⟨c, hc⟩⁻¹, Subgroup.Normal.conj_mem o' ho' ⟨c, hc⟩, rfl⟩

end CFSG.GH74.GLS.Balance.SolvComp

namespace CFSG.OddStandard.Solomon75.Sec6Fus
open Subgroup
open CFSG
open CFSG.GH74.GLS
open scoped commutatorElement
variable {X : Type} [Group X]

public theorem zStar_le (H : Subgroup X) : zStar H ≤ H := by
  unfold zStar
  exact inf_le_left

end CFSG.OddStandard.Solomon75.Sec6Fus

namespace CFSG.RankThree.PartTwo.Sec17.PropU
open CFSG
open CFSG.GH74.GLS

public theorem not_three_dvd_card_pPrimeCoreOf {G : Type} [Group G] [Finite G] (F : Subgroup G) :
    ¬ 3 ∣ Nat.card ↥(pPrimeCoreOf 3 F) := by
  have h := CFSG.pPrimeCore_coprime_card (p := 3) (G := ↥F)
  have hcard : Nat.card ↥(pPrimeCoreOf 3 F) = Nat.card ↥(CFSG.pPrimeCore 3 ↥F) :=
    Nat.card_congr
      (Subgroup.equivMapOfInjective (CFSG.pPrimeCore 3 ↥F) F.subtype F.subtype_injective).toEquiv.symm
  rw [hcard]
  exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mp h

end CFSG.RankThree.PartTwo.Sec17.PropU

namespace CFSG.RankThree.PartTwo.Sec15.Proof1515Res
open CFSG
open CFSG.GH74.GLS
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem mem_oRes3_of_pow {Y : Subgroup G} {y : G} (hy : y ∈ Y) {k : ℕ} (hk : y ^ 3 ^ k = 1) :
    y ∈ oPrimeResidualOf 3 Y :=
  ⟨⟨y, hy⟩, Subgroup.subset_closure ⟨k, Subtype.ext (by simpa using hk)⟩, rfl⟩

end CFSG.RankThree.PartTwo.Sec15.Proof1515Res

namespace CFSG.GH74.GLS
open Subgroup
open CFSG
open scoped commutatorElement

public theorem mem_centralizerSection_bot_iff {G : Type*} [Group G] {K : Subgroup G} {c : G} :
    c ∈ centralizerSection K ⊥ ↔ ∀ k ∈ K, k * c = c * k := by
  refine ⟨fun ⟨_, _, hk⟩ k hk' => ?_, fun hc' => ?_⟩
  · have := hk k hk'
    rw [Subgroup.mem_bot] at this
    exact commutatorElement_eq_one_iff_mul_comm.1 this
  · have hfix : ∀ k' ∈ K, c * k' * c⁻¹ = k' := fun k' hk' => by
      rw [← hc' k' hk']; group
    have hfix' : ∀ k' ∈ K, c⁻¹ * k' * c = k' := fun k' hk' => by
      rw [mul_assoc, hc' k' hk', ← mul_assoc]; simp
    refine ⟨?_, ?_, fun k hk => ?_⟩
    · rw [mem_normalizer_iff]
      intro k
      refine ⟨fun hk => by rw [hfix k hk]; exact hk, fun hk' => ?_⟩
      have h1 := hfix' _ hk'
      have h2 : c⁻¹ * (c * k * c⁻¹) * c = k := by group
      rw [h2] at h1
      rw [h1]; exact hk'
    · rw [mem_normalizer_iff]
      intro k
      simp [Subgroup.mem_bot]
    · rw [Subgroup.mem_bot]
      exact commutatorElement_eq_one_iff_mul_comm.2 (hc' k hk)

end CFSG.GH74.GLS

namespace CFSG.GH74.GLS.Stage2.Signalizer.L52Two
open Subgroup
open CFSG
open CFSG.GH74
open CFSG.GH74.GLS
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem commutator_mem_O_of_mk_comm {H : Subgroup G} {x y : ↥H}
    (h : QuotientGroup.mk' (pPrimeCore 2 ↥H) x * QuotientGroup.mk' (pPrimeCore 2 ↥H) y =
      QuotientGroup.mk' (pPrimeCore 2 ↥H) y * QuotientGroup.mk' (pPrimeCore 2 ↥H) x) :
    ⁅(x : G), (y : G)⁆ ∈ pPrimeCoreOf 2 H := by
  have hk : ⁅x, y⁆ ∈ pPrimeCore 2 ↥H := by
    rw [← QuotientGroup.ker_mk' (pPrimeCore 2 ↥H), MonoidHom.mem_ker, map_commutatorElement,
      commutatorElement_eq_one_iff_mul_comm]
    exact h
  exact ⟨_, hk, rfl⟩

end CFSG.GH74.GLS.Stage2.Signalizer.L52Two

namespace CFSG.GH74.GLS.Stage2.Final.Thm4
open Subgroup
open CFSG
open CFSG.GH74
open CFSG.GH74.GLS
variable {G : Type} [Group G]

public theorem _root_.CFSG.GH74.GLS.Stage2.Local.P34.pLayerOf_eq_map_P34 (p : ℕ) (H : Subgroup G) :
    pLayerOf p H = (pLayer ↥H p).map H.subtype := by
  apply le_antisymm
  · refine sSup_le fun L hL => ?_
    obtain ⟨hLH, hL2⟩ := hL
    rw [← Subgroup.map_subgroupOf_eq_of_le hLH]
    exact Subgroup.map_mono (le_sSup hL2)
  · rw [Subgroup.map_le_iff_le_comap]
    refine sSup_le fun M hM => ?_
    rw [← Subgroup.map_le_iff_le_comap]
    refine le_sSup ⟨?_, ?_⟩
    · rintro _ ⟨m, -, rfl⟩
      exact m.2
    · have : (M.map H.subtype).subgroupOf H = M :=
        Subgroup.comap_map_eq_self_of_injective H.subtype_injective M
      rw [this]
      exact hM

end CFSG.GH74.GLS.Stage2.Final.Thm4

namespace CFSG.GH74.GLS.Stage2.Bender.Thm1
open Subgroup
open CFSG
open CFSG.GH74
open CFSG.GH74.GLS
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

end CFSG.GH74.GLS.Stage2.Bender.Thm1

namespace CFSG.GH74.GLS.IVK.Proofs2.Ivk47ab
open CFSG.GH74.GLS
open Subgroup
open scoped MatrixGroups
variable {A : Type*} {B : Type*} [Group A] [Group B]

public theorem oPrimeResidual_map_equiv (p : ℕ) (e : A ≃* B) :
    (oPrimeResidual p A).map e.toMonoidHom = oPrimeResidual p B := by
  unfold oPrimeResidual
  rw [MonoidHom.map_closure]
  congr 1
  ext y
  constructor
  · rintro ⟨x, ⟨k, hk⟩, rfl⟩
    exact ⟨k, by rw [MulEquiv.coe_toMonoidHom, ← map_pow, hk, map_one]⟩
  · rintro ⟨k, hk⟩
    refine ⟨e.symm y, ⟨k, ?_⟩, by simp⟩
    apply e.injective
    rw [map_pow, map_one, MulEquiv.apply_symm_apply, hk]

end CFSG.GH74.GLS.IVK.Proofs2.Ivk47ab

namespace CFSG.GH74.GLS.Stage2.Signalizer.Ivk8.L182
open Subgroup
open CFSG
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.GH74.GLS.Stage1.Thm3.Sec4.le_pPrimeCoreOf' {N X : Subgroup G} (hNX : N ≤ X)
    (hnorm : ∀ x ∈ X, ∀ n ∈ N, x * n * x⁻¹ ∈ N) (hodd : Odd (Nat.card ↥N)) :
    N ≤ pPrimeCoreOf 2 X := by
  have hnormal : (N.subgroupOf X).Normal := ⟨fun a ha h => by
    rw [Subgroup.mem_subgroupOf] at ha ⊢
    simpa using hnorm (h : G) h.2 (a : G) ha⟩
  have hcop' : Nat.Coprime 2 (Nat.card ↥(N.subgroupOf X)) := by
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hNX).toEquiv]
    exact Nat.coprime_two_left.2 hodd
  have hle : N.subgroupOf X ≤ pPrimeCore 2 ↥X := le_sSup ⟨hnormal, hcop'⟩
  rw [← Subgroup.map_subgroupOf_eq_of_le hNX]
  exact Subgroup.map_mono hle

end CFSG.GH74.GLS.Stage2.Signalizer.Ivk8.L182

namespace CFSG.GH74.GLS.Stage4.Rest.F1Loc

public theorem _root_.CFSG.GH74.GLS.Stage4.Rest.t2C_oPrimeResidualOf_eq_closure {G : Type} [Group G] (p : ℕ) (X : Subgroup G) :
    oPrimeResidualOf p X = Subgroup.closure {x : G | x ∈ X ∧ ∃ k : ℕ, x ^ p ^ k = 1} := by
  unfold oPrimeResidualOf oPrimeResidual
  rw [MonoidHom.map_closure]
  congr 1
  ext x
  constructor
  · rintro ⟨y, ⟨k, hk⟩, rfl⟩
    exact ⟨y.2, k, by simpa using congrArg Subtype.val hk⟩
  · rintro ⟨hx, k, hk⟩
    exact ⟨⟨x, hx⟩, ⟨k, Subtype.ext (by simpa using hk)⟩, rfl⟩

end CFSG.GH74.GLS.Stage4.Rest.F1Loc

namespace CFSG.GH74.GLS.Stage4.Rest.F1Loc

public theorem _root_.CFSG.OddStandard.SmallF3.Omega.aor_mem_oPrimeResidualOf_of_two_element {G : Type} [Group G] {X : Subgroup G} {y : G} (hy : y ∈ X)
    (h : ∃ k : ℕ, y ^ (2 ^ k) = 1) : y ∈ oPrimeResidualOf 2 X := by
  obtain ⟨k, hk⟩ := h
  exact ⟨⟨y, hy⟩, Subgroup.subset_closure ⟨k, Subtype.ext (by simpa using hk)⟩, rfl⟩

end CFSG.GH74.GLS.Stage4.Rest.F1Loc

namespace CFSG.GH74.GLS.TwoThin
open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.GH74.GLS.Stage2.Local.P27.pLayerOf_le_P27 (p : ℕ) (H : Subgroup G) : pLayerOf p H ≤ H := sSup_le fun _ hL => hL.1

end CFSG.GH74.GLS.TwoThin

namespace CFSG.GH74.GLS.LU.Local
open Subgroup
open CFSG
open CFSG.GH74.GLS
variable {G : Type} [Group G]

public theorem odd_orderOf_pPrimeCoreOf [Finite G] {X : Subgroup G} {a : G} (ha : a ∈ pPrimeCoreOf 2 X) :
    Odd (orderOf a) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨a', ha', rfl⟩ := Subgroup.mem_map.mp ha
  have hcop : Nat.Coprime 2 (Nat.card (pPrimeCore 2 ↥X)) := pPrimeCore_coprime_card
  have hd : orderOf a' ∣ Nat.card (pPrimeCore 2 ↥X) := Subgroup.orderOf_dvd_natCard _ ha'
  have hodd : Odd (orderOf a') :=
    Nat.coprime_two_left.1 (Nat.Coprime.coprime_dvd_right hd hcop)
  have h2 : orderOf ((a' : ↥X) : G) = orderOf a' := Subgroup.orderOf_coe _
  rw [show (X.subtype a' : G) = ((a' : ↥X) : G) from rfl, h2]
  exact hodd

end CFSG.GH74.GLS.LU.Local

namespace CFSG.GH74.GLS.Stage1.Main
open Subgroup
open CFSG
open CFSG.GH74
open CFSG.GH74.GLS
variable {Y : Type} [Group Y] [Finite Y]

omit [Finite Y] in
public theorem pgroup_le_oPrimeResidual {T : Subgroup Y} (hT : IsPGroup 2 ↥T) : T ≤ oPrimeResidual 2 Y := by
  intro x hx
  apply Subgroup.subset_closure
  obtain ⟨k, hk⟩ := hT ⟨x, hx⟩
  exact ⟨k, by simpa using congrArg Subtype.val hk⟩

end CFSG.GH74.GLS.Stage1.Main

namespace CFSG.GH74.Generic.S3
open CFSG
open CFSG.ABGLocalTools
open Subgroup

public theorem _root_.CFSG.GH74.GLS.C3.Layer1.Thm1L3.card_le_of_isPGroup_of_isSylowOf {G : Type} [Group G] [Finite G] {P K S : Subgroup G}
    (hP : IsPGroup 2 ↥P) (hPK : P ≤ K) (hS : IsSylowOf 2 S K) : Nat.card ↥P ≤ Nat.card ↥S := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨m, hm⟩ := hP.exists_card_eq
  have hdvd : 2 ^ m ∣ Nat.card ↥K := hm ▸ Subgroup.card_dvd_of_le hPK
  have hle : m ≤ (Nat.card ↥K).factorization 2 :=
    (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two Nat.card_pos.ne').1 hdvd
  rw [hm, hS.card_eq]
  exact Nat.pow_le_pow_right (by norm_num) hle

end CFSG.GH74.Generic.S3

namespace CFSG.GH74.GLS.Stage2.Bender.Thm2
open Subgroup
open CFSG
open CFSG.GH74
open CFSG.GH74.GLS
open scoped commutatorElement
variable {G : Type} [Group G]

public theorem _root_.CFSG.GH74.GLS.Stage2.Bender.Thm1.pPrimeCoreOf_conj_of_mem {p : ℕ} {N : Subgroup G} {n x : G} (hn : n ∈ N) (hx : x ∈ pPrimeCoreOf p N) :
    n * x * n⁻¹ ∈ pPrimeCoreOf p N := by
  obtain ⟨y, hy, rfl⟩ := hx
  exact ⟨⟨n, hn⟩ * y * ⟨n, hn⟩⁻¹, (CFSG.pPrimeCore_normal (p := p) (G := ↥N)).conj_mem y hy _, rfl⟩

end CFSG.GH74.GLS.Stage2.Bender.Thm2

namespace CFSG.GH74.Generic.BProg.B3.S3T2A7
open CFSG
open CFSG.GH74
open CFSG.GH74.GLS
open Subgroup
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.GH74.GLS.Stage2.Signalizer.Odd87.subsec_le_pPrimeCoreOf_of_odd {X : Type*} [Group X] {A Z : Subgroup X} (hAZ : A ≤ Z)
    (hnorm : Z ≤ normalizer (A : Set X)) (hodd : Odd (Nat.card ↥A)) : A ≤ pPrimeCoreOf 2 Z := by
  have hnormal : (A.subgroupOf Z).Normal := by
    refine ⟨fun u hu h => ?_⟩
    rw [Subgroup.mem_subgroupOf] at hu ⊢
    simpa using (Subgroup.mem_normalizer_iff.mp (hnorm h.2) u).mp hu
  have hcop : Nat.Coprime 2 (Nat.card (A.subgroupOf Z)) := by
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hAZ).toEquiv]
    exact Nat.coprime_two_left.2 hodd
  have hle : A.subgroupOf Z ≤ pPrimeCore 2 ↥Z := le_sSup ⟨hnormal, hcop⟩
  rw [← Subgroup.map_subgroupOf_eq_of_le hAZ]
  exact Subgroup.map_mono hle

end CFSG.GH74.Generic.BProg.B3.S3T2A7

namespace CFSG.GH74.GLS.Stage2.Signalizer.Odd87

public theorem subsec_pPrimeCoreOf_map {X Y : Type*} [Group X] [Group Y] (f : X →* Y)
    (hf : Function.Injective f) (K : Subgroup X) :
    pPrimeCoreOf 2 (K.map f) = (pPrimeCoreOf 2 K).map f := by
  unfold pPrimeCoreOf
  let ψ : K ≃* K.map f := K.equivMapOfInjective f hf
  rw [← pPrimeCore_map_iso 2 ψ, Subgroup.map_map, Subgroup.map_map]
  congr 1

end CFSG.GH74.GLS.Stage2.Signalizer.Odd87

namespace CFSG.GH74.Generic.BProg.B2.SD.TwoA7Geo
open CFSG
open CFSG.GH74
open CFSG.GH74.GLS
open Subgroup
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem le_normalizer_pPrimeCoreOf' (M : Subgroup G) : M ≤ normalizer (pPrimeCoreOf 2 M : Set G) := by
  have hnormal : (pPrimeCore 2 ↥M).Normal := pPrimeCore_normal
  have key : ∀ m ∈ M, ∀ n ∈ pPrimeCoreOf 2 M, m * n * m⁻¹ ∈ pPrimeCoreOf 2 M := by
    intro m hm n hn
    obtain ⟨n0, hn0, rfl⟩ := Subgroup.mem_map.1 hn
    exact Subgroup.mem_map.2 ⟨⟨m, hm⟩ * n0 * ⟨m, hm⟩⁻¹, hnormal.conj_mem n0 hn0 ⟨m, hm⟩, by simp⟩
  intro m hm
  rw [Subgroup.mem_normalizer_iff]
  intro n
  exact ⟨fun hn => key m hm n hn, fun hn => by
    have := key m⁻¹ (inv_mem hm) _ hn
    simpa [mul_assoc] using this⟩

end CFSG.GH74.Generic.BProg.B2.SD.TwoA7Geo

namespace CFSG.RankThree.PartTwo.Sec14.Ronan148M
open CFSG
open CFSG.GH74.GLS
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.RankThree.PartTwo.Sec17.oPrimeResidualOf_mono' {p : ℕ} {K H : Subgroup G} (h : K ≤ H) :
    oPrimeResidualOf p K ≤ oPrimeResidualOf p H := by
  rintro _ ⟨x, hx, rfl⟩
  have key : ∀ y : ↥K, y ∈ oPrimeResidual p ↥K → (y : G) ∈ oPrimeResidualOf p H := by
    intro y hy
    induction hy using Subgroup.closure_induction with
    | mem z hz =>
      obtain ⟨k, hk⟩ := hz
      refine ⟨⟨z, h z.2⟩, Subgroup.subset_closure ⟨k, ?_⟩, rfl⟩
      apply Subtype.ext
      simpa using congrArg Subtype.val hk
    | one => exact Subgroup.one_mem _
    | mul y z _ _ hy hz => simpa using (oPrimeResidualOf p H).mul_mem hy hz
    | inv y _ hy => simpa using (oPrimeResidualOf p H).inv_mem hy
  exact key x hx

end CFSG.RankThree.PartTwo.Sec14.Ronan148M

namespace CFSG.RankThree.PartTwo.Sec15.SimsBaumann
open CFSG
open CFSG.GH74.GLS
open scoped MatrixGroups

public theorem sbkgrp_exists_pow_mem_oResidual {Y : Type} [Group Y] [Finite Y] (x : Y) :
    ∃ k : ℕ, x ^ 2 ^ k ∈ oResidual 2 Y := by
  obtain ⟨k, m, hm, hn⟩ := Nat.exists_eq_two_pow_mul_odd (orderOf_pos x).ne'
  refine ⟨k, Subgroup.subset_closure ?_⟩
  show Nat.Coprime (orderOf (x ^ 2 ^ k)) 2
  rw [orderOf_pow_of_dvd (pow_ne_zero _ two_ne_zero) ⟨m, hn⟩, hn,
    Nat.mul_div_cancel_left _ (by positivity)]
  exact hm.coprime_two_right

end CFSG.RankThree.PartTwo.Sec15.SimsBaumann

namespace CFSG.OddStandard.Solomon75
open Subgroup
open CFSG
open CFSG.GH74.GLS
open scoped commutatorElement
variable {X : Type} [Group X] [Finite X]

omit [Finite X] in
public theorem ctl_conj_mem_cs {K M : Subgroup X} {c x : X}
    (hcK : c ∈ normalizer (K : Set X)) (hcM : c ∈ normalizer (M : Set X))
    (hx : x ∈ centralizerSection K M) : c * x * c⁻¹ ∈ centralizerSection K M := by
  obtain ⟨hxK, hxM, hxc⟩ := hx
  refine ⟨mul_mem (mul_mem hcK hxK) (inv_mem hcK), mul_mem (mul_mem hcM hxM) (inv_mem hcM),
    fun k hk => ?_⟩
  have hk' : c⁻¹ * k * c⁻¹⁻¹ ∈ K := (mem_normalizer_iff.1 (inv_mem hcK) k).1 hk
  have h2 : c * ⁅c⁻¹ * k * c⁻¹⁻¹, x⁆ * c⁻¹ ∈ M := (mem_normalizer_iff.1 hcM _).1 (hxc _ hk')
  have h3 : ⁅k, c * x * c⁻¹⁆ = c * ⁅c⁻¹ * k * c⁻¹⁻¹, x⁆ * c⁻¹ := by
    simp only [commutatorElement_def]
    group
  rw [h3]
  exact h2

end CFSG.OddStandard.Solomon75

namespace CFSG.GH74.Generic.BProg.B2
open CFSG
open CFSG.GH74
open CFSG.GH74.GLS
open Subgroup
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G] {K : Subgroup G}

public theorem eq_one_of_two_pow_of_mem_pPrimeCoreOf {K : Subgroup G} {c : G}
    (hc : c ∈ pPrimeCoreOf 2 K) {n : ℕ} (hcn : c ^ (2 ^ n) = 1) : c = 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨k, hk, rfl⟩ := hc
  have hkn : k ^ (2 ^ n) = 1 := Subtype.ext (by simpa using hcn)
  have h1 : orderOf k ∣ 2 ^ n := orderOf_dvd_of_pow_eq_one hkn
  have h2 : orderOf k ∣ Nat.card (pPrimeCore 2 ↥K) := Subgroup.orderOf_dvd_natCard _ hk
  have h3 : orderOf k = 1 :=
    Nat.eq_one_of_dvd_coprimes ((CFSG.pPrimeCore_coprime_card (p := 2) (G := ↥K)).pow_left n) h1 h2
  rw [orderOf_eq_one_iff.1 h3]
  simp

end CFSG.GH74.Generic.BProg.B2

namespace CFSG.GH74.GLS.IsAConfigW
open Subgroup
open CFSG
variable {G : Type} [Group G] [Finite G] {x : G} {K : Subgroup G}

omit [Finite G] in
public theorem CxK_le_C : CxK x K ≤ centralizer ({x} : Set G) := by
  unfold CxK; exact inf_le_left

end CFSG.GH74.GLS.IsAConfigW

namespace CFSG.OddStandard.Solomon75
open Subgroup
open CFSG
open CFSG.GH74.GLS
open scoped commutatorElement
variable {X : Type} [Group X] [Finite X]

omit [Finite X] in
public theorem cn_mem_of_central {L : Subgroup X} (hZ : center (↥L ⧸ pPrimeCore 2 ↥L) = ⊥)
    {g : X} (hgL : g ∈ L) (hg : ∀ l ∈ L, ⁅l, g⁆ ∈ pPrimeCoreOf 2 L) : g ∈ pPrimeCoreOf 2 L := by
  set π : ↥L →* ↥L ⧸ pPrimeCore 2 ↥L := QuotientGroup.mk' (pPrimeCore 2 ↥L) with hπ
  have hcen : π ⟨g, hgL⟩ ∈ center (↥L ⧸ pPrimeCore 2 ↥L) := by
    rw [Subgroup.mem_center_iff]
    intro x
    obtain ⟨l, rfl⟩ := QuotientGroup.mk'_surjective (pPrimeCore 2 ↥L) x
    obtain ⟨y, hy, hye⟩ := hg l l.2
    have hy' : y = ⁅l, (⟨g, hgL⟩ : ↥L)⁆ := Subtype.ext hye
    have h1 : π ⁅l, (⟨g, hgL⟩ : ↥L)⁆ = 1 := by
      rw [← hy']
      exact (QuotientGroup.eq_one_iff y).2 hy
    rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm] at h1
    exact h1
  rw [hZ, Subgroup.mem_bot] at hcen
  exact ⟨⟨g, hgL⟩, (QuotientGroup.eq_one_iff _).1 hcen, rfl⟩

end CFSG.OddStandard.Solomon75

namespace CFSG.GH74.GLS.SP.Local

public theorem fitK2_le_pPrimeCoreOf {H : Type*} [Group H] {X W : Subgroup H}
    (hWX : W ≤ X) (hnorm : ∀ c ∈ X, ∀ w ∈ W, c * w * c⁻¹ ∈ W) (hodd : Odd (Nat.card ↥W)) :
    W ≤ pPrimeCoreOf 2 X := by
  have hN : (W.subgroupOf X).Normal := ⟨fun n hn g => by
    rw [Subgroup.mem_subgroupOf] at hn ⊢
    simpa using hnorm g g.2 n hn⟩
  have hodd' : Odd (Nat.card ↥(W.subgroupOf X)) := by
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hWX).toEquiv]
    exact hodd
  have hle : W.subgroupOf X ≤ pPrimeCore 2 ↥X :=
    le_sSup ⟨hN, Nat.coprime_two_left.mpr hodd'⟩
  rw [← Subgroup.map_subgroupOf_eq_of_le hWX]
  exact Subgroup.map_mono hle

end CFSG.GH74.GLS.SP.Local

namespace CFSG.GH74.GLS.Stage1.Thm6.Prod

public theorem oResidual_le_of_isPGroup_quotient {Y : Type*} [Group Y] {N : Subgroup Y} [N.Normal]
    (h : IsPGroup 2 (Y ⧸ N)) : oResidual 2 Y ≤ N := by
  refine (Subgroup.closure_le N).mpr ?_
  intro y hy
  have hy' : Nat.Coprime (orderOf y) 2 := hy
  obtain ⟨k, hk⟩ := (IsPGroup.iff_orderOf).mp h (QuotientGroup.mk y)
  have hd : orderOf (QuotientGroup.mk y : Y ⧸ N) ∣ orderOf y :=
    orderOf_map_dvd (QuotientGroup.mk' N) y
  rw [hk] at hd
  have hcop : Nat.Coprime (2 ^ k) (orderOf y) := (Nat.Coprime.pow_left k (hy'.symm))
  have h1 : 2 ^ k = 1 := Nat.Coprime.eq_one_of_dvd hcop hd
  have hone : orderOf (QuotientGroup.mk y : Y ⧸ N) = 1 := by rw [hk, h1]
  exact (QuotientGroup.eq_one_iff y).mp (orderOf_eq_one_iff.mp hone)

end CFSG.GH74.GLS.Stage1.Thm6.Prod

namespace CFSG.RankThree.PartTwo.Sec15.SimsBaumann
open CFSG
open CFSG.RankThree
open CFSG.RankThree.PartTwo
open CFSG.GH74.GLS

public theorem _root_.CFSG.GH74.Uniqueness.SU.SU4.normal_oResidual (Y : Type*) [Group Y] : (oResidual 2 Y).Normal := by
  refine ⟨fun n hn g => ?_⟩
  unfold oResidual at hn ⊢
  induction hn using Subgroup.closure_induction with
  | mem x hx =>
    refine Subgroup.subset_closure ?_
    have h1 : orderOf ((MulAut.conj g).toMonoidHom x) = orderOf x :=
      orderOf_injective (MulAut.conj g).toMonoidHom (MulAut.conj g).injective x
    have h2 : (MulAut.conj g).toMonoidHom x = g * x * g⁻¹ := rfl
    rw [h2] at h1
    show Nat.Coprime (orderOf (g * x * g⁻¹)) 2
    rw [h1]
    exact hx
  | one => simp
  | mul a b _ _ iha ihb =>
    have : g * (a * b) * g⁻¹ = (g * a * g⁻¹) * (g * b * g⁻¹) := by group
    rw [this]
    exact Subgroup.mul_mem _ iha ihb
  | inv a _ iha =>
    have : g * a⁻¹ * g⁻¹ = (g * a * g⁻¹)⁻¹ := by group
    rw [this]
    exact Subgroup.inv_mem _ iha

end CFSG.RankThree.PartTwo.Sec15.SimsBaumann

namespace CFSG.GH74.GLS.PU3.Thm5
open Subgroup
open CFSG
open CFSG.GH74.GLS
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.OddStandard.Solomon75.Sec5Two.mem_pPrimeCoreOf_iff' {X : Subgroup G} (x : X) :
    (x : G) ∈ pPrimeCoreOf 2 X ↔ x ∈ pPrimeCore 2 ↥X :=
  Subgroup.mem_map_iff_mem X.subtype_injective

end CFSG.GH74.GLS.PU3.Thm5

namespace CFSG.GH74.GLS.LU.Local
open Subgroup
open CFSG
open CFSG.GH74.GLS
open scoped Pointwise
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem le_pPrimeCoreOf_odd {N X : Subgroup G} (hNX : N ≤ X)
    (hnorm : X ≤ Subgroup.normalizer (N : Set G)) (hcop : Nat.Coprime 2 (Nat.card N)) :
    N ≤ pPrimeCoreOf 2 X := by
  have hnormal : (N.subgroupOf X).Normal := by
    refine ⟨fun a ha h => ?_⟩
    rw [Subgroup.mem_subgroupOf] at ha ⊢
    simpa using (Subgroup.mem_normalizer_iff.mp (hnorm h.2) a).mp ha
  have hcop' : Nat.Coprime 2 (Nat.card (N.subgroupOf X)) := by
    rwa [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hNX).toEquiv]
  have hle : N.subgroupOf X ≤ pPrimeCore 2 X := le_sSup ⟨hnormal, hcop'⟩
  rw [← Subgroup.map_subgroupOf_eq_of_le hNX]
  exact Subgroup.map_mono hle

end CFSG.GH74.GLS.LU.Local

namespace CFSG.GH74.GLS.Stage2.Final

public theorem _root_.CFSG.GH74.GLS.Stage2.Final.Thm4.pPrimePCore_map_equiv {H H' : Type*} [Group H] [Group H'] (p : ℕ) (e : H ≃* H') :
    (pPrimePCore p H).map e.toMonoidHom = pPrimePCore p H' := by
  have hN := CFSG.pPrimeCore_map_iso p e
  let ē : H ⧸ pPrimeCore p H ≃* H' ⧸ pPrimeCore p H' := QuotientGroup.congr _ _ e hN
  have hP : (pCore p (H ⧸ pPrimeCore p H)).map ē.toMonoidHom = pCore p (H' ⧸ pPrimeCore p H') :=
    CFSG.pCore_map_iso p ē
  ext x
  rw [Subgroup.mem_map_equiv]
  unfold pPrimePCore
  rw [Subgroup.mem_comap, Subgroup.mem_comap, ← hP, Subgroup.mem_map_equiv]
  have : ē.symm ((QuotientGroup.mk' (pPrimeCore p H')) x) =
      (QuotientGroup.mk' (pPrimeCore p H)) (e.symm x) := by
    apply ē.injective
    rw [MulEquiv.apply_symm_apply]
    have h1 := QuotientGroup.congr_mk (pPrimeCore p H) (pPrimeCore p H') e hN (e.symm x)
    have h2 : ē ((e.symm x : H) : H ⧸ pPrimeCore p H) = ((e (e.symm x) : H') : H' ⧸ pPrimeCore p H') := h1
    show (x : H' ⧸ pPrimeCore p H') = ē ((e.symm x : H) : H ⧸ pPrimeCore p H)
    rw [h2]
    simp
  rw [this]

end CFSG.GH74.GLS.Stage2.Final

namespace CFSG.GH74.GLS.Stage2.Final.ModelLQ

public theorem _root_.CFSG.GH74.GLS.Stage1.Thm2.Recip.IG327B.pLayerOf_eq_map' {G : Type*} [Group G] (p : ℕ) (H : Subgroup G) :
    pLayerOf p H = (pLayer ↥H p).map H.subtype := by
  apply le_antisymm
  · refine sSup_le fun L hL => ?_
    obtain ⟨hLH, hL2⟩ := hL
    rw [← Subgroup.map_subgroupOf_eq_of_le hLH]
    exact Subgroup.map_mono (le_sSup hL2)
  · rw [Subgroup.map_le_iff_le_comap]
    refine sSup_le fun M hM => ?_
    rw [← Subgroup.map_le_iff_le_comap]
    refine le_sSup ⟨?_, ?_⟩
    · rintro _ ⟨m, -, rfl⟩
      exact m.2
    · have : (M.map H.subtype).subgroupOf H = M :=
        Subgroup.comap_map_eq_self_of_injective H.subtype_injective M
      rw [this]
      exact hM

end CFSG.GH74.GLS.Stage2.Final.ModelLQ

namespace CFSG.GH74.GLS.Stage2.Signalizer.Odd87
open Subgroup
open CFSG
open CFSG.GH74
open CFSG.GH74.GLS
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem mem_normalizer_pPrimeCoreOf_of_mem {J : Subgroup G} {g : G} (hg : g ∈ J) :
    g ∈ normalizer ((pPrimeCoreOf 2 J : Subgroup G) : Set G) := by
  rw [Subgroup.mem_normalizer_iff]
  intro y
  refine ⟨fun hy => conj_mem_pPrimeCoreOf_of_mem hg hy, fun hy => ?_⟩
  have h := conj_mem_pPrimeCoreOf_of_mem (inv_mem hg) hy
  simpa [mul_assoc] using h

end CFSG.GH74.GLS.Stage2.Signalizer.Odd87

namespace CFSG.LocalAnalysis.GLTheoremB.MovingAround.InputsMisc8
open CFSG.GH74.GLS (oPrimeResidual)

public theorem oRes_normal (Y : Type*) [Group Y] : (oPrimeResidual 3 Y).Normal := by
  refine ⟨fun n hn g => ?_⟩
  have hle : (oPrimeResidual 3 Y).map (MulAut.conj g).toMonoidHom ≤ oPrimeResidual 3 Y := by
    rw [oPrimeResidual, MonoidHom.map_closure]
    apply Subgroup.closure_mono
    rintro _ ⟨x, ⟨k, hk⟩, rfl⟩
    exact ⟨k, by simp [MulAut.conj_apply, conj_pow, hk]⟩
  exact hle ⟨n, hn, rfl⟩

end CFSG.LocalAnalysis.GLTheoremB.MovingAround.InputsMisc8

namespace CFSG.LocalAnalysis.GLTheoremB.MovingAround.Lemma1316

public theorem _root_.CFSG.GH74.GLS.Stage2.Final.Thm4.oResidual_normal_aux (p : ℕ) (X : Type) [Group X] :
    (CFSG.GH74.GLS.oResidual p X).Normal := by
  refine ⟨fun n hn g => ?_⟩
  have hle : Subgroup.closure {x : X | Nat.Coprime (orderOf x) p} ≤
      (Subgroup.closure {x : X | Nat.Coprime (orderOf x) p}).comap (MulAut.conj g).toMonoidHom := by
    rw [Subgroup.closure_le]
    intro x hx
    have hx' : Nat.Coprime (orderOf x) p := hx
    have ho : orderOf ((MulAut.conj g).toMonoidHom x) = orderOf x :=
      orderOf_injective (MulAut.conj g).toMonoidHom (MulAut.conj g).injective x
    refine Subgroup.mem_comap.2 (Subgroup.subset_closure ?_)
    show Nat.Coprime (orderOf ((MulAut.conj g).toMonoidHom x)) p
    rw [ho]
    exact hx'
  exact Subgroup.mem_comap.1 (hle hn)

end CFSG.LocalAnalysis.GLTheoremB.MovingAround.Lemma1316

namespace CFSG.GH74.GLS
open Subgroup
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

public theorem _root_.CFSG.GH74.GLS.EvenCore.coprime_card_pPrimeCoreOf_two (C : Subgroup G) : Nat.Coprime 2 (Nat.card (pPrimeCoreOf 2 C)) := by
  unfold pPrimeCoreOf
  rw [Subgroup.card_map_of_injective C.subtype_injective]
  exact pPrimeCore_coprime_card

end CFSG.GH74.GLS

namespace CFSG.GH74.GLS.Stage2.Signalizer.Ivk8
open Subgroup
open CFSG
open CFSG.GH74
open CFSG.GH74.GLS
variable {G : Type} [Group G]

public theorem pPrimeCoreOf_conj_mem [Finite G] {X : Subgroup G} {g y : G} (hg : g ∈ X)
    (hy : y ∈ pPrimeCoreOf 2 X) : g * y * g⁻¹ ∈ pPrimeCoreOf 2 X := by
  obtain ⟨m, hm, rfl⟩ := hy
  exact ⟨⟨g, hg⟩ * m * ⟨g, hg⟩⁻¹,
    (pPrimeCore_normal (G := ↥X)).conj_mem m hm ⟨g, hg⟩, rfl⟩

end CFSG.GH74.GLS.Stage2.Signalizer.Ivk8

namespace CFSG.GH74.GLS.Stage2.Bender.Thm2.L128
open Subgroup
open CFSG
open CFSG.GH74
open CFSG.GH74.GLS
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem pPrimeCoreOf_le (N : Subgroup G) : pPrimeCoreOf 2 N ≤ N := by
  rintro _ ⟨y, -, rfl⟩
  exact y.2

end CFSG.GH74.GLS.Stage2.Bender.Thm2.L128

namespace CFSG.GH74.GLS.Stage2.Signalizer.Ivk8.K0
open Subgroup
open CFSG
open CFSG.GH74
open CFSG.GH74.GLS
open scoped commutatorElement
variable {G : Type} [Group G]

public theorem quasisimple_of_isCompIn {H J : Subgroup G} (h : IsCompIn H J) : IsQuasisimple ↥J :=
  CFSG.LocalCores.isQuasisimple_of_mulEquiv (Subgroup.subgroupOfEquivOfLe h.1) h.2.1

end CFSG.GH74.GLS.Stage2.Signalizer.Ivk8.K0

namespace CFSG.RankThree.PartTwo.Sec21.Item222Proof

public theorem oPrimeResidual_three_eq_top {X : Type*} [Group X] [Finite X] [IsSimpleGroup X]
    (h3 : 3 ∣ Nat.card X) : CFSG.GH74.GLS.oPrimeResidual 3 X = ⊤ := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have := LocalAnalysis.GLTheoremB.MovingAround.InputsMisc8.oRes_normal X
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (CFSG.GH74.GLS.oPrimeResidual 3 X) with
    hb | ht
  · exfalso
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' 3 h3
    have hmem : x ∈ CFSG.GH74.GLS.oPrimeResidual 3 X :=
      Subgroup.subset_closure ⟨1, by rw [pow_one, ← hx, pow_orderOf_eq_one]⟩
    rw [hb, Subgroup.mem_bot] at hmem
    rw [hmem, orderOf_one] at hx
    norm_num at hx
  · exact ht

end CFSG.RankThree.PartTwo.Sec21.Item222Proof

namespace CFSG.GH74.GLS.Bg.Iii2
open Subgroup
open CFSG
open CFSG.GH74
open CFSG.GH74.GLS
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem mem_pPrimeCoreOf_iff {K : Subgroup G} {g : G} :
    g ∈ pPrimeCoreOf 2 K ↔ ∃ h : g ∈ K, (⟨g, h⟩ : ↥K) ∈ pPrimeCore 2 ↥K := by
  unfold pPrimeCoreOf
  constructor
  · rintro ⟨g', hg', rfl⟩
    exact ⟨g'.2, hg'⟩
  · rintro ⟨h, hg⟩
    exact ⟨⟨g, h⟩, hg, rfl⟩

end CFSG.GH74.GLS.Bg.Iii2

namespace CFSG.GH74.GLS.Stage2.Bender.Thm2.L915
open Subgroup
open CFSG
open CFSG.GH74
open CFSG.GH74.GLS
open scoped commutatorElement Pointwise
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem pPrimeCoreOf_conj {H : Subgroup G} {h : G} (hh : h ∈ H) {o : G} (ho : o ∈ pPrimeCoreOf 2 H) :
    h * o * h⁻¹ ∈ pPrimeCoreOf 2 H := by
  obtain ⟨o', ho', rfl⟩ := ho
  exact ⟨⟨h, hh⟩ * o' * ⟨h, hh⟩⁻¹, (inferInstance : (pPrimeCore 2 ↥H).Normal).conj_mem o' ho' ⟨h, hh⟩, rfl⟩

end CFSG.GH74.GLS.Stage2.Bender.Thm2.L915

namespace CFSG.OddStandard.Solomon75
open Subgroup
open CFSG
open CFSG.GH74.GLS
open scoped commutatorElement
variable {X : Type} [Group X] [Finite X]

public theorem inf_pPrimeCoreOf_le_pPrimeCoreOf {A L : Subgroup X} (hAL : A ≤ L) :
    A ⊓ pPrimeCoreOf 2 L ≤ pPrimeCoreOf 2 A := by
  have hfact : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set M : Subgroup ↥A := (A ⊓ pPrimeCoreOf 2 L).subgroupOf A with hM
  have hMnormal : M.Normal := by
    refine ⟨fun n hn g => ?_⟩
    rw [hM, Subgroup.mem_subgroupOf] at hn ⊢
    refine ⟨A.mul_mem (A.mul_mem g.2 hn.1) (A.inv_mem g.2), ?_⟩
    exact (Subgroup.mem_normalizer_iff.1 (Stage2.Signalizer.Odd87.mem_normalizer_pPrimeCoreOf_of_mem (hAL g.2))
      (n : X)).1 hn.2
  have hMcard : Nat.Coprime 2 (Nat.card M) := by
    have h1 : Nat.card M = Nat.card ↥(A ⊓ pPrimeCoreOf 2 L) :=
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe inf_le_left).toEquiv
    have h2 : Nat.card ↥(A ⊓ pPrimeCoreOf 2 L) ∣ Nat.card ↥(pPrimeCoreOf 2 L) :=
      Subgroup.card_dvd_of_le inf_le_right
    have h3 : Nat.card ↥(pPrimeCoreOf 2 L) = Nat.card (pPrimeCore 2 ↥L) :=
      Subgroup.card_map_of_injective L.subtype_injective
    rw [h1]
    exact Nat.Coprime.coprime_dvd_right (h3 ▸ h2) pPrimeCore_coprime_card
  have hMle : M ≤ pPrimeCore 2 ↥A := le_sSup ⟨hMnormal, hMcard⟩
  intro x hx
  have hxM : (⟨x, hx.1⟩ : ↥A) ∈ M := hx
  exact ⟨⟨x, hx.1⟩, hMle hxM, rfl⟩

end CFSG.OddStandard.Solomon75
