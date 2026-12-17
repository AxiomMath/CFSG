module

public import Mathlib
public import CFSG.Open.Defs

public section

namespace CFSG.LieType.BorelTits

open CFSG.Open

universe u v

section PCore

variable {G : Type u} [Group G] (r : ℕ)

theorem pCore_normal : (pCore r G).Normal := by
  rw [CFSG.pCore_eq_iSup]
  rw [← sSup_range]
  refine Subgroup.sSup_normal _ ?_
  rintro _ ⟨N, rfl⟩
  change (⨆ (_ : N.Normal), ⨆ (_ : IsPGroup r N), N).Normal
  rw [← sSup_range]
  refine Subgroup.sSup_normal _ ?_
  rintro _ ⟨hN, rfl⟩
  change (⨆ (_ : IsPGroup r N), N).Normal
  rw [← sSup_range]
  refine Subgroup.sSup_normal _ ?_
  rintro _ ⟨_, rfl⟩
  exact hN

theorem le_pCore {N : Subgroup G} (hN : N.Normal) (hp : IsPGroup r N) : N ≤ pCore r G :=
  le_sSup ⟨hN, hp⟩

theorem pCore_isPGroup [Finite G] [Fact r.Prime] : IsPGroup r (pCore r G) := by
  obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow r G))
  have hle : pCore r G ≤ (P : Subgroup G) := by
    rw [CFSG.pCore_eq_iSup]
    refine iSup_le fun N => iSup_le fun hN => iSup_le fun hp => ?_
    exact hp.le_sylow_of_normal P
  exact P.isPGroup.to_le hle

theorem map_pCore_le {H : Type v} [Group H] (f : G →* H) (hf : Function.Surjective f) :
    (pCore r G).map f ≤ pCore r H := by
  rw [CFSG.pCore_eq_iSup r G, CFSG.pCore_eq_iSup r H]
  rw [Subgroup.map_iSup]
  refine iSup_le fun N => ?_
  rw [Subgroup.map_iSup]
  refine iSup_le fun hN => ?_
  rw [Subgroup.map_iSup]
  refine iSup_le fun hp => ?_
  exact le_iSup_of_le (N.map f) (le_iSup_of_le (hN.map f hf) (le_iSup_of_le (hp.map f) le_rfl))

theorem map_pCore_mulEquiv {H : Type v} [Group H] (e : G ≃* H) :
    (pCore r G).map e.toMonoidHom = pCore r H := by
  refine le_antisymm (map_pCore_le r e.toMonoidHom e.surjective) ?_
  have h := Subgroup.map_mono (f := e.toMonoidHom)
    (map_pCore_le r e.symm.toMonoidHom e.symm.surjective)
  rw [Subgroup.map_map] at h
  have hid : e.toMonoidHom.comp e.symm.toMonoidHom = MonoidHom.id H := by
    ext x; simp
  rwa [hid, Subgroup.map_id] at h

theorem pCore_characteristic : (pCore r G).Characteristic := by
  refine Subgroup.characteristic_iff_map_eq.mpr fun φ => ?_
  exact map_pCore_mulEquiv r φ

theorem pCoreOf_le (H : Subgroup G) : pCoreOf r H ≤ H :=
  Subgroup.map_subtype_le _

theorem pCoreOf_isPGroup [Finite G] [Fact r.Prime] (H : Subgroup G) :
    IsPGroup r (pCoreOf r H) :=
  (pCore_isPGroup (G := H) r).map H.subtype

theorem le_pCoreOf {N H : Subgroup G} (hNH : N ≤ H) (hN : (N.subgroupOf H).Normal)
    (hp : IsPGroup r N) : N ≤ pCoreOf r H := by
  have hsub : IsPGroup r (N.subgroupOf H) :=
    hp.of_equiv (Subgroup.subgroupOfEquivOfLe hNH).symm
  have hcore : N.subgroupOf H ≤ pCore r H := le_pCore r hN hsub
  rw [← Subgroup.map_subgroupOf_eq_of_le hNH]
  exact Subgroup.map_mono hcore

theorem le_pCoreOf_of_le_normalizer {N H : Subgroup G} (hNH : N ≤ H)
    (hnorm : H ≤ Subgroup.normalizer (N : Set G)) (hp : IsPGroup r N) : N ≤ pCoreOf r H := by
  refine le_pCoreOf r hNH ?_ hp
  refine ⟨fun x hx h => ?_⟩
  rw [Subgroup.mem_subgroupOf] at hx ⊢
  have := (Subgroup.mem_normalizer_iff.mp (hnorm h.2) x).mp hx
  simpa using this

theorem le_normalizer_pCoreOf (H : Subgroup G) :
    H ≤ Subgroup.normalizer (pCoreOf r H : Set G) := by
  have : (pCore r H).Characteristic := pCore_characteristic r
  exact Subgroup.le_normalizer.trans (Holt.General.NoRelevant.normalizer_le_normalizer_map _)

theorem normalizer_le_normalizer_pCoreOf (H : Subgroup G) :
    Subgroup.normalizer (H : Set G) ≤ Subgroup.normalizer (pCoreOf r H : Set G) := by
  have : (pCore r H).Characteristic := pCore_characteristic r
  exact Holt.General.NoRelevant.normalizer_le_normalizer_map _

theorem le_pCoreOf_normalizer [Finite G] (U : Subgroup G) (hU : IsPGroup r U) :
    U ≤ pCoreOf r (Subgroup.normalizer (U : Set G)) :=
  le_pCoreOf_of_le_normalizer r Subgroup.le_normalizer le_rfl hU

theorem pCoreOf_map_mulEquiv {H' : Type v} [Group H'] (e : G ≃* H') (H : Subgroup G) :
    pCoreOf r (H.map e.toMonoidHom) = (pCoreOf r H).map e.toMonoidHom := by
  unfold pCoreOf
  let φ : H ≃* H.map e.toMonoidHom := e.subgroupMap H
  rw [← map_pCore_mulEquiv r φ, Subgroup.map_map, Subgroup.map_map]
  congr 1

end PCore

variable {X : Type u} [Group X]

@[expose] def Conclusion (r : ℕ) (U : Subgroup X) : Prop :=
  ∃ (S : Sylow r X) (P : Subgroup X), P ≠ ⊤ ∧
    Subgroup.normalizer (U : Set X) ≤ P ∧
    pCoreOf r (Subgroup.normalizer (U : Set X)) ≤ pCoreOf r P ∧
    U ≤ pCoreOf r P ∧
    Subgroup.normalizer ((S : Subgroup X) : Set X) ≤ P

variable (X) in
@[expose] def Holds (r : ℕ) : Prop :=
  ∀ U : Subgroup X, U ≠ ⊥ → IsPGroup r U → Conclusion r U

theorem conclusion_of_core [Finite X] (r : ℕ) (U : Subgroup X) (hU : IsPGroup r U)
    (S : Sylow r X) (P : Subgroup X) (hP : P ≠ ⊤)
    (hN : Subgroup.normalizer (U : Set X) ≤ P)
    (hcore : pCoreOf r (Subgroup.normalizer (U : Set X)) ≤ pCoreOf r P)
    (hS : Subgroup.normalizer ((S : Subgroup X) : Set X) ≤ P) : Conclusion r U :=
  ⟨S, P, hP, hN, hcore, (le_pCoreOf_normalizer r U hU).trans hcore, hS⟩

theorem Conclusion.map_mulEquiv {Y : Type v} [Group Y] [Finite X] {r : ℕ} [Fact r.Prime]
    (e : X ≃* Y) {U : Subgroup X} (h : Conclusion r U) :
    Conclusion r (U.map e.toMonoidHom) := by
  obtain ⟨S, P, hP, hN, hcore, hU, hS⟩ := h
  have hmap : ∀ A B : Subgroup X, A ≤ B → A.map e.toMonoidHom ≤ B.map e.toMonoidHom :=
    fun A B h => Subgroup.map_mono h
  have hsurj : Function.Surjective e.toMonoidHom := e.surjective
  refine ⟨Sylow.mapSurjective hsurj S, P.map e.toMonoidHom, ?_, ?_, ?_, ?_, ?_⟩
  · intro htop
    apply hP
    have := congrArg (Subgroup.map e.symm.toMonoidHom) htop
    rw [Subgroup.map_map] at this
    have hid : e.symm.toMonoidHom.comp e.toMonoidHom = MonoidHom.id X := by ext x; simp
    rw [hid, Subgroup.map_id] at this
    rw [this]
    exact Subgroup.map_top_of_surjective _ e.symm.surjective
  · rw [← Subgroup.map_equiv_normalizer_eq]
    exact hmap _ _ hN
  · rw [← Subgroup.map_equiv_normalizer_eq, pCoreOf_map_mulEquiv, pCoreOf_map_mulEquiv]
    exact hmap _ _ hcore
  · rw [pCoreOf_map_mulEquiv]
    exact hmap _ _ hU
  · rw [Sylow.coe_mapSurjective]
    rw [← Subgroup.map_equiv_normalizer_eq]
    exact hmap _ _ hS

theorem Holds.of_mulEquiv {Y : Type v} [Group Y] [Finite X] {r : ℕ} [Fact r.Prime]
    (e : X ≃* Y) (h : Holds X r) : Holds Y r := by
  intro V hV hVp
  have hVeq : (V.map e.symm.toMonoidHom).map e.toMonoidHom = V := by
    rw [Subgroup.map_map]
    have hid : e.toMonoidHom.comp e.symm.toMonoidHom = MonoidHom.id Y := by ext x; simp
    rw [hid, Subgroup.map_id]
  have hne : V.map e.symm.toMonoidHom ≠ ⊥ := by
    intro hbot
    apply hV
    rw [← hVeq, hbot, Subgroup.map_bot]
  have := (h _ hne (hVp.map e.symm.toMonoidHom)).map_mulEquiv e
  rwa [hVeq] at this

end CFSG.LieType.BorelTits

end

namespace CFSG.Quasithin.F53Push
open CFSG.Open
open scoped commutatorElement

public theorem _root_.CFSG.ASVolI.burnsideB2d_pCoreOf_top (H : Type) [Group H] :
    pCoreOf 2 (⊤ : Subgroup H) = CFSG.Open.pCore 2 H := by
  have := CFSG.LieType.BorelTits.map_pCore_mulEquiv 2 (Subgroup.topEquiv : (⊤ : Subgroup H) ≃* H)
  unfold pCoreOf
  rw [← this]
  rfl

end CFSG.Quasithin.F53Push

namespace CFSG.Quasithin.Vol2.Ch11.SecS
open CFSG.Open
variable {G : Type} [Group G]

public theorem isSolvable_pCoreOf_two [Finite G] (K : Subgroup G) : Group.IsSolvable ↥(pCoreOf 2 K) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have := (CFSG.LieType.BorelTits.pCoreOf_isPGroup 2 K).isNilpotent
  infer_instance

end CFSG.Quasithin.Vol2.Ch11.SecS

namespace CFSG.Quasithin.H.Mathieu.H16Pf
open CFSG.Open

public theorem _root_.CFSG.ASVolI.burnsideF4j_pCoreOf_map {X G : Type} [Group X] [Group G] (f : X →* G)
    (hf : Function.Injective f) (K : Subgroup X) :
    pCoreOf 2 (K.map f) = (pCoreOf 2 K).map f := by
  unfold pCoreOf
  rw [← CFSG.LieType.BorelTits.map_pCore_mulEquiv 2 (K.equivMapOfInjective f hf),
    Subgroup.map_map, Subgroup.map_map]
  rfl

end CFSG.Quasithin.H.Mathieu.H16Pf

namespace CFSG.LocalAnalysis.UniquenessCase.UC22.R8107E3
open CFSG.Open
open Subgroup
variable {G : Type} [Group G] [Finite G]

public theorem eq_one_of_mem_of_mem_pCoreOf {R L : Subgroup G} (hR : IsPGroup 3 R) {x : G}
    (hxR : x ∈ R) (hxO : x ∈ pCoreOf 2 L) : x = 1 :=
  Subgroup.disjoint_def.1 (IsPGroup.disjoint_of_ne 3 2 (by norm_num) R (pCoreOf 2 L) hR
    (CFSG.LieType.BorelTits.pCoreOf_isPGroup 2 L)) hxR hxO

end CFSG.LocalAnalysis.UniquenessCase.UC22.R8107E3

namespace CFSG.GroupTheory
open CFSG.Open
open Subgroup
open scoped commutatorElement Pointwise
variable {Ω : Type} [Group Ω] [Finite Ω] {G : Subgroup Ω}

public theorem pCoreOf_le_pCoreOf_of_le_ereg {H : Subgroup Ω} (hHG : H ≤ G)
    (hQH : pCoreOf 2 G ≤ H) : pCoreOf 2 G ≤ pCoreOf 2 H :=
  CFSG.LieType.BorelTits.le_pCoreOf_of_le_normalizer 2 hQH
    (hHG.trans (CFSG.LieType.BorelTits.le_normalizer_pCoreOf 2 G))
    (CFSG.LieType.BorelTits.pCoreOf_isPGroup 2 G)

end CFSG.GroupTheory

namespace CFSG.Quasithin.H13.KGInsp
open CFSG.Open
variable {X : Type} [Group X]

end CFSG.Quasithin.H13.KGInsp

namespace CFSG.RankThree.PartTwo.Sec15.Proof155R2
open CFSG
open scoped commutatorElement Pointwise
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.ASVolI.burnsideC6h_c63_commutator_le_pCore (K : Subgroup G) :
    ⁅CFSG.Open.pCoreOf 2 K, K⁆ ≤ CFSG.Open.pCoreOf 2 K :=
  Subgroup.le_normalizer_iff_commutator_le_left.mp
    (CFSG.LieType.BorelTits.le_normalizer_pCoreOf 2 K)

end CFSG.RankThree.PartTwo.Sec15.Proof155R2

namespace CFSG.ClassicalInvolution.Q3.TC.Thin
open CFSG
open CFSG.Open
variable {G : Type} [Group G] [Finite G]

public theorem _root_.CFSG.Quasithin.S1549D.pCoreOf_le_pCoreOf_of_normalizes {H H' : Subgroup G} (hle : H ≤ H')
    (hN : H' ≤ Subgroup.normalizer (H : Set G)) : pCoreOf 2 H ≤ pCoreOf 2 H' := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact LieType.BorelTits.le_pCoreOf_of_le_normalizer 2 ((LieType.BorelTits.pCoreOf_le 2 _).trans hle)
    (hN.trans (LieType.BorelTits.normalizer_le_normalizer_pCoreOf 2 _))
    (LieType.BorelTits.pCoreOf_isPGroup 2 _)

end CFSG.ClassicalInvolution.Q3.TC.Thin

namespace CFSG.Quasithin.HSRuLoc.Mod
open CFSG.Open
open CFSG.LieType.BorelTits
open scoped commutatorElement
variable {H : Type} [Group H]

public theorem pCoreOf_le_of_normal_in [Finite H] {N K : Subgroup H} (hNK : N ≤ K)
    (hn : (N.subgroupOf K).Normal) : pCoreOf 2 N ≤ pCoreOf 2 K := by
  have hK : K ≤ Subgroup.normalizer (N : Set H) :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer hNK).mp hn
  exact le_pCoreOf_of_le_normalizer 2 ((pCoreOf_le 2 N).trans hNK)
    (hK.trans (normalizer_le_normalizer_pCoreOf 2 N)) (pCoreOf_isPGroup 2 N)

end CFSG.Quasithin.HSRuLoc.Mod

namespace CFSG.Quasithin.EmptyFaithfulMultiple.L1547
open CFSG.Open
open CFSG.LieType.BorelTits
variable {G : Type*} [Group G] [Finite G]

omit [Finite G] in
public theorem pCoreOf_le_top_of_isSubnormal [Finite G] {p : ℕ} [Fact p.Prime] {K : Subgroup G}
    (hK : K.IsSubnormal) : pCoreOf p K ≤ pCoreOf p ⊤ := by
  induction hK with
  | top => exact le_rfl
  | step H K hle hK hN ih =>
    refine le_trans ?_ ih
    refine le_pCoreOf_of_le_normalizer p ((pCoreOf_le p H).trans hle) ?_ (pCoreOf_isPGroup p H)
    intro m hm
    have hmH : m ∈ Subgroup.normalizer (H : Set G) :=
      (Subgroup.normal_subgroupOf_iff_le_normalizer hle).mp hN hm
    exact normalizer_le_normalizer_pCoreOf p H hmH

end CFSG.Quasithin.EmptyFaithfulMultiple.L1547

namespace CFSG.Quasithin.H13.U3.GC137
open Subgroup
open CFSG.Open
open scoped commutatorElement
variable {G : Type} [Group G]

end CFSG.Quasithin.H13.U3.GC137

namespace CFSG.Quasithin.EmptyFaithfulMultiple

public theorem normalCore_eq_pCore {A : Type*} [Group A] [Finite A] {P : Subgroup A} (hP : IsPGroup 2 P)
    (hidx : ¬ 2 ∣ P.index) : P.normalCore = Open.pCore 2 A := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  apply le_antisymm
  · exact CFSG.LieType.BorelTits.le_pCore 2 (Subgroup.normalCore_normal P)
      (hP.to_le (Subgroup.normalCore_le P))
  · have hN : (Open.pCore 2 A).Normal := CFSG.LieType.BorelTits.pCore_normal 2
    rw [Subgroup.normal_le_normalCore]
    exact (CFSG.LieType.BorelTits.pCore_isPGroup 2).le_sylow_of_normal (hP.toSylow hidx)

end CFSG.Quasithin.EmptyFaithfulMultiple

namespace CFSG.Quasithin.SimsF5
open CFSG.Open
open scoped Pointwise

public theorem mono_pCoreOf_conj {G : Type*} [Group G] (H : Subgroup G) {n r : G} (hn : n ∈ H)
    (hr : r ∈ pCoreOf 2 H) : n * r * n⁻¹ ∈ pCoreOf 2 H := by
  obtain ⟨o', ho', rfl⟩ := hr
  exact ⟨⟨n, hn⟩ * o' * ⟨n, hn⟩⁻¹,
    (CFSG.LieType.BorelTits.pCore_normal (G := ↥H) 2).conj_mem o' ho' _, rfl⟩

end CFSG.Quasithin.SimsF5

namespace CFSG.Quasithin.E2.Pair
open CFSG.Open
variable {G : Type*} [Group G] {X : Subgroup G} [Finite G]

end CFSG.Quasithin.E2.Pair

namespace CFSG.LocalAnalysis.GLTheoremB.MovingAround.Lemma129
open CFSG.Open
variable {G : Type} [Group G] [Finite G] {M : Subgroup G} {A : Subgroup G}

omit [Finite G] in
public theorem A_le_normalizer_pCoreOf_two {M A : Subgroup G} (hA : A ≤ M) :
    A ≤ Subgroup.normalizer (pCoreOf 2 M : Set G) := fun _a ha =>
  CFSG.LieType.BorelTits.le_normalizer_pCoreOf 2 M (hA ha)

end CFSG.LocalAnalysis.GLTheoremB.MovingAround.Lemma129

namespace CFSG.Quasithin.H13.S1248
open CFSG.Open
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.Quasithin.Vol2.Ch10.SecB.pCoreOf_normalizer_ne_bot' {W : Subgroup G} (hW : IsPGroup 2 W) (hW1 : W ≠ ⊥) :
    pCoreOf 2 (Subgroup.normalizer (W : Set G)) ≠ ⊥ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  intro h
  apply hW1
  have hle : W ≤ pCoreOf 2 (Subgroup.normalizer (W : Set G)) :=
    CFSG.LieType.BorelTits.le_pCoreOf_of_le_normalizer 2 Subgroup.le_normalizer le_rfl hW
  rw [h] at hle
  exact le_bot_iff.1 hle

end CFSG.Quasithin.H13.S1248

namespace CFSG.Quasithin.H13
open CFSG.Open
variable {H : Type*} [Group H]

public theorem _root_.CFSG.Quasithin.He7.pCoreOf_two_eq_bot_of_simple [Finite H] {X : Subgroup H} (hs : IsSimpleGroup X)
    (hX : ¬ IsPGroup 2 X) :
    pCoreOf 2 X = ⊥ := by
  have hle := LieType.BorelTits.pCoreOf_le 2 X
  have hnormal : ((pCoreOf 2 X).subgroupOf X).Normal :=
    Subgroup.normal_subgroupOf_of_le_normalizer (LieType.BorelTits.le_normalizer_pCoreOf 2 X)
  rcases hs.eq_bot_or_eq_top_of_normal ((pCoreOf 2 X).subgroupOf X) with h | h
  · rw [← Subgroup.map_subgroupOf_eq_of_le hle, h, Subgroup.map_bot]
  · exfalso
    apply hX
    have hXP : X ≤ pCoreOf 2 X := by
      intro x hx
      have h1 : (⟨x, hx⟩ : X) ∈ (pCoreOf 2 X).subgroupOf X := h ▸ Subgroup.mem_top _
      exact h1
    exact (LieType.BorelTits.pCoreOf_isPGroup 2 X).to_le hXP

end CFSG.Quasithin.H13

namespace CFSG.Quasithin.H13.U3
open Subgroup
open CFSG.Open
variable {G : Type} [Group G]

public theorem _root_.CFSG.LocalAnalysis.RankThreeTheoremC.KFactProofs.Campbell.hypPCore_conj_pCoreOf {K : Subgroup G} {t : G} (ht : t ∈ normalizer (K : Set G)) {x : G}
    (hx : x ∈ pCoreOf 2 K) : t * x * t⁻¹ ∈ pCoreOf 2 K :=
  (mem_normalizer_iff.mp (LieType.BorelTits.normalizer_le_normalizer_pCoreOf 2 K ht) x).mp hx

end CFSG.Quasithin.H13.U3

namespace CFSG.Quasithin.H13.L128Four
open CFSG.Open
open scoped IsMulCommutative
variable {G : Type} [Group G] [Finite G] {T : Subgroup G} {L : Subgroup G}

public theorem pCoreOf_eq_inf_pCoreOf_sup (hTL : T ≤ Subgroup.normalizer (L : Set G)) :
    pCoreOf 2 L = L ⊓ pCoreOf 2 (L ⊔ T) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine le_antisymm (le_inf (LieType.BorelTits.pCoreOf_le 2 L) ?_) ?_
  · exact LieType.BorelTits.le_pCoreOf_of_le_normalizer 2
      ((LieType.BorelTits.pCoreOf_le 2 L).trans le_sup_left)
      (sup_le (LieType.BorelTits.le_normalizer_pCoreOf 2 L)
        (hTL.trans (LieType.BorelTits.normalizer_le_normalizer_pCoreOf 2 L)))
      (LieType.BorelTits.pCoreOf_isPGroup 2 L)
  · refine LieType.BorelTits.le_pCoreOf 2 inf_le_left
      ((Subgroup.normal_subgroupOf_iff_le_normalizer inf_le_left).mpr fun l hl =>
        Subgroup.inf_normalizer_le_normalizer_inf ⟨Subgroup.le_normalizer hl,
          LieType.BorelTits.le_normalizer_pCoreOf 2 _ (Subgroup.mem_sup_left hl)⟩)
      ((LieType.BorelTits.pCoreOf_isPGroup 2 _).to_le inf_le_right)

end CFSG.Quasithin.H13.L128Four

namespace CFSG.Quasithin.Vol2.Ch10.SecB.C10KH
open CFSG.Open
open CFSG.LieType.BorelTits
open scoped Pointwise
variable {G : Type*} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.Quasithin.card_eq_card_pCoreOf_mul_relIndex (Y : Subgroup G) :
    Nat.card Y = Nat.card (pCoreOf 2 Y) * (pCoreOf 2 Y).relIndex Y := by
  have h := Subgroup.relIndex_mul_card (pCoreOf 2 Y) Y
  rw [inf_eq_left.2 (pCoreOf_le 2 Y)] at h
  rw [← h, mul_comm]

end CFSG.Quasithin.Vol2.Ch10.SecB.C10KH

namespace CFSG.Quasithin.H13.L32A
open CFSG.Open
open CFSG.LieType.BorelTits
variable {G : Type} [Group G] [Finite G]

public theorem card_pCoreOf_pow (H : Subgroup G) : ∃ k : ℕ, Nat.card (pCoreOf 2 H) = 2 ^ k := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact (pCoreOf_isPGroup 2 H).exists_card_eq

end CFSG.Quasithin.H13.L32A

namespace CFSG.Quasithin
open CFSG.Open
open scoped Pointwise commutatorElement
variable {G : Type} [Group G]

public theorem zb_normalizes_pCoreOf {L : Subgroup G} {s : G}
    (hs : s ∈ Subgroup.normalizer (L : Set G)) :
    s ∈ Subgroup.normalizer ((pCoreOf 2 L : Subgroup G) : Set G) :=
  CFSG.LieType.BorelTits.normalizer_le_normalizer_pCoreOf 2 L hs

end CFSG.Quasithin

namespace CFSG.LocalAnalysis.WeakClosure81
open CFSG.Open
open Subgroup
open scoped Pointwise commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem conj_mem_pCoreOf_iff {H : Subgroup G} {g : G} (hg : g ∈ H) (y : G) :
    g * y * g⁻¹ ∈ pCoreOf 2 H ↔ y ∈ pCoreOf 2 H :=
  (Subgroup.mem_normalizer_iff.1 (CFSG.LieType.BorelTits.le_normalizer_pCoreOf 2 H hg) y).symm

end CFSG.LocalAnalysis.WeakClosure81

namespace CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8.R8105
open CFSG.Open
open Subgroup
open scoped Pointwise
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.ASVolI.burnsideF429_pCoreOf_eq_self {p : ℕ} {H : Subgroup G} (hH : IsPGroup p H) :
    pCoreOf p H = H :=
  le_antisymm (CFSG.LieType.BorelTits.pCoreOf_le p H)
    (CFSG.LieType.BorelTits.le_pCoreOf_of_le_normalizer (r := p) (N := H) (H := H) le_rfl
      (Subgroup.le_normalizer) hH)

end CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8.R8105

namespace CFSG.Quasithin.S1567
open CFSG.Open
open CFSG.LieType.BorelTits
variable {G : Type*} [Group G] [Finite G]

public theorem pCoreOf_eq_inf_pCoreOf_of_normal {Y H : Subgroup G} (hYH : Y ≤ H)
    (hH : H ≤ Subgroup.normalizer (Y : Set G)) : pCoreOf 2 Y = Y ⊓ pCoreOf 2 H := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  apply le_antisymm
  · refine le_inf (pCoreOf_le 2 Y) ?_
    exact le_pCoreOf_of_le_normalizer 2 ((pCoreOf_le 2 Y).trans hYH)
      (hH.trans (normalizer_le_normalizer_pCoreOf 2 Y)) (pCoreOf_isPGroup 2 Y)
  · refine le_pCoreOf_of_le_normalizer 2 inf_le_left (fun y hy => ?_)
      (pCoreOf_isPGroup 2 H).to_inf_right
    exact Subgroup.inf_normalizer_le_normalizer_inf
      ⟨Subgroup.le_normalizer hy, le_normalizer_pCoreOf 2 H (hYH hy)⟩

end CFSG.Quasithin.S1567

namespace CFSG.Quasithin.Vol2.Ch11.SecD
open CFSG.Open
open scoped Pointwise
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem inf_le_pCoreOf_of_normalizer {A P : Subgroup G} (hP : IsPGroup 2 P)
    (hAP : A ≤ Subgroup.normalizer (P : Set G)) : A ⊓ P ≤ pCoreOf 2 A := by
  refine CFSG.LieType.BorelTits.le_pCoreOf 2 inf_le_left ⟨fun x hx a => ?_⟩
    (hP.to_le inf_le_right)
  rw [Subgroup.mem_subgroupOf] at hx ⊢
  refine ⟨A.mul_mem (A.mul_mem a.2 hx.1) (A.inv_mem a.2), ?_⟩
  exact (Subgroup.mem_normalizer_iff.mp (hAP a.2) x).mp hx.2

end CFSG.Quasithin.Vol2.Ch11.SecD

namespace CFSG.Quasithin.H13.L32A.Setting147
open CFSG.Open
open CFSG.LieType.BorelTits
variable {G : Type} [Group G] [Finite G]

public theorem _root_.CFSG.Quasithin.H13.L32A.C.pCoreOf_inf_le_of_le {A X : Subgroup G} (hXA : X ≤ A) : pCoreOf 2 A ⊓ X ≤ pCoreOf 2 X := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact le_pCoreOf_of_le_normalizer 2 inf_le_right
    (fun x hx => Subgroup.inf_normalizer_le_normalizer_inf
      ⟨le_normalizer_pCoreOf 2 A (hXA hx), Subgroup.le_normalizer hx⟩)
    ((pCoreOf_isPGroup 2 A).to_le inf_le_left)

end CFSG.Quasithin.H13.L32A.Setting147

namespace CFSG.LocalAnalysis.RankThreeTheoremC
open Subgroup
variable {G : Type} [Group G] [Finite G]

public theorem sr628_exists_pGroup {F : Subgroup G} [Group.IsNilpotent F] {q : ℕ}
    [Fact q.Prime] {g : G} (hgF : g ∈ F) (hg : orderOf g = q) :
    ∃ Q : Subgroup G, IsPGroup q Q ∧ Q ≤ F ∧ g ∈ Q ∧
      normalizer (F : Set G) ≤ normalizer (Q : Set G) := by
  have hzp : IsPGroup q (zpowers (⟨g, hgF⟩ : F)) := by
    refine IsPGroup.of_card (n := 1) ?_
    rw [Nat.card_zpowers, ← Subgroup.orderOf_coe, pow_one]
    exact hg
  obtain ⟨S, hS⟩ := hzp.exists_le_sylow
  have hSc : (S : Subgroup F).Characteristic := Sylow.characteristic_of_normal S inferInstance
  exact ⟨(S : Subgroup F).map F.subtype, S.isPGroup.map F.subtype, Subgroup.map_subtype_le _,
    ⟨⟨g, hgF⟩, hS (mem_zpowers _), rfl⟩,
    Holt.General.NoRelevant.normalizer_le_normalizer_map _⟩

end CFSG.LocalAnalysis.RankThreeTheoremC

namespace CFSG.Quasithin.B1Red
open CFSG.Open
open scoped commutatorElement
variable {Ω : Type*} [Group Ω]

end CFSG.Quasithin.B1Red

namespace CFSG.Quasithin.F112R.St84.Sp44
open CFSG.Open
open scoped commutatorElement IsMulCommutative Pointwise
variable {G : Type} [Group G]

public theorem _root_.CFSG.LocalAnalysis.UniquenessCase.PartOne.Theorem82E3.ONan.normalizer_pCoreOf_le {L P : Subgroup G}
    (h : P ≤ Subgroup.normalizer (L : Set G)) :
    P ≤ Subgroup.normalizer (pCoreOf 2 L : Set G) :=
  h.trans (CFSG.LieType.BorelTits.normalizer_le_normalizer_pCoreOf 2 L)

end CFSG.Quasithin.F112R.St84.Sp44

namespace CFSG.Quasithin.S153F
open CFSG.Open
open CFSG.LieType.BorelTits
open scoped commutatorElement
variable {G : Type} [Group G]

public theorem _root_.CFSG.Quasithin.Setting1422.eq_one_of_odd_of_mem_pCoreOf [Finite G] {X : Subgroup G} {x : G} (hx : x ∈ pCoreOf 2 X)
    (ho : Odd (orderOf x)) : x = 1 := by
  obtain ⟨k, hk⟩ := (pCoreOf_isPGroup 2 X) ⟨x, hx⟩
  have hx2 : x ^ 2 ^ k = 1 := by simpa using congrArg Subtype.val hk
  have hd : orderOf x ∣ 2 ^ k := orderOf_dvd_of_pow_eq_one hx2
  have hcop : Nat.Coprime (orderOf x) (2 ^ k) :=
    Nat.Coprime.pow_right k (Nat.coprime_two_right.mpr ho)
  exact orderOf_eq_one_iff.mp (Nat.Coprime.eq_one_of_dvd hcop hd)

end CFSG.Quasithin.S153F

namespace CFSG.Quasithin.H13.Ch4.NSB
open CFSG.Open
open CFSG.LieType.BorelTits
open scoped commutatorElement Pointwise
variable {G : Type} [Group G] [Finite G] {L : Subgroup G}

omit [Finite G] in
public theorem conj_mem_pCoreOf_nsb324a {L : Subgroup G} {l : G} (hl : l ∈ L) {c : G}
    (hc : c ∈ pCoreOf 2 L) : l * c * l⁻¹ ∈ pCoreOf 2 L :=
  (Subgroup.mem_normalizer_iff.mp (CFSG.LieType.BorelTits.le_normalizer_pCoreOf 2 L hl) c).mp hc

end CFSG.Quasithin.H13.Ch4.NSB

namespace CFSG.Quasithin.E2.E22N.E111L.KMI
open CFSG.Open
variable {G : Type} [Group G]

public theorem _root_.CFSG.Quasithin.H13.I1277.pcore_normal (K : Subgroup G) :
    ∀ k ∈ K, ∀ n ∈ pCoreOf 2 K, k * n * k⁻¹ ∈ pCoreOf 2 K := by
  intro k hk n hn
  obtain ⟨n', hn', rfl⟩ := Subgroup.mem_map.1 hn
  have hnorm := CFSG.LieType.BorelTits.pCore_normal (G := ↥K) 2
  exact Subgroup.mem_map.2 ⟨⟨k, hk⟩ * n' * ⟨k, hk⟩⁻¹, hnorm.conj_mem n' hn' ⟨k, hk⟩, by simp⟩

end CFSG.Quasithin.E2.E22N.E111L.KMI

namespace CFSG.LocalAnalysis.GLTheoremB.MovingAround.Claims126b
open CFSG.Open
variable {G : Type} [Group G] [Finite G]

public theorem not_three_dvd_pCoreOf_two (J : Subgroup G) : ¬ 3 ∣ Nat.card ↥(pCoreOf 2 J) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨k, hk⟩ := (CFSG.LieType.BorelTits.pCoreOf_isPGroup 2 J).exists_card_eq
  rw [hk]
  exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).1 (Nat.Coprime.pow_right k (by norm_num))

end CFSG.LocalAnalysis.GLTheoremB.MovingAround.Claims126b

namespace CFSG.Quasithin.H13.KG1468
open CFSG.Open
open CFSG.LieType.BorelTits
variable {Y : Type} {Y' : Type} [Group Y] [Group Y']

end CFSG.Quasithin.H13.KG1468

namespace CFSG.Quasithin.MS93
open scoped commutatorElement
variable {G : Type} [Group G] {L : Subgroup G}

public theorem isPGroup_pCore_two [Finite G] (L : Subgroup G) : IsPGroup 2 ↥(CFSG.pCore 2 ↥L) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact CFSG.LieType.BorelTits.pCore_isPGroup 2

end CFSG.Quasithin.MS93

namespace CFSG.Quasithin.F6.GoldAmL3c
open CFSG.Open
open CFSG.LieType.BorelTits
variable {D : Type*} [Group D] {A : Subgroup D}

public theorem _root_.CFSG.LocalAnalysis.EvenBN.Tits.N.P4.conj_mem_pCoreOf_two {h : D} (hh : h ∈ A) {q : D} (hq : q ∈ pCoreOf 2 A) :
    h * q * h⁻¹ ∈ pCoreOf 2 A :=
  (Subgroup.mem_normalizer_iff.mp (le_normalizer_pCoreOf 2 A hh) q).mp hq

end CFSG.Quasithin.F6.GoldAmL3c

namespace CFSG.Quasithin.E2.E22N.E111R
open CFSG.Open
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.LocalAnalysis.UniquenessCase.UC22.pCoreOf_top_eq_pCore_two : pCoreOf 2 (⊤ : Subgroup G) = CFSG.Open.pCore 2 G := by
  unfold pCoreOf
  rw [← CFSG.LieType.BorelTits.map_pCore_mulEquiv 2 (Subgroup.topEquiv (G := G)).symm,
    Subgroup.map_map]
  have : (Subgroup.subtype ⊤).comp (Subgroup.topEquiv (G := G)).symm.toMonoidHom =
      MonoidHom.id G := by
    ext x
    rfl
  rw [this, Subgroup.map_id]

end CFSG.Quasithin.E2.E22N.E111R

namespace CFSG.Quasithin.H13.NQCat.G24X3
open CFSG.Open
open CFSG.LieType.BorelTits
variable {G : Type*} {G' : Type*} [Group G] [Group G']

public theorem _root_.CFSG.ASVolI.burnsideB46_pCoreOf_map (f : G →* G') (hf : Function.Injective f) (X : Subgroup G) :
    pCoreOf 2 (X.map f) = (pCoreOf 2 X).map f := by
  let e : ↥X ≃* ↥(X.map f) := X.equivMapOfInjective f hf
  have h1 := map_pCore_mulEquiv 2 e
  unfold pCoreOf
  rw [← h1, Subgroup.map_map, Subgroup.map_map]
  congr 1

end CFSG.Quasithin.H13.NQCat.G24X3

namespace CFSG.ComponentClassification.AS81.Sec3
open Subgroup
open CFSG.Open
open scoped Pointwise
variable {H : Type*} {G : Type*} [Group H] [Group G] {f : H →* G}

public theorem _root_.CFSG.Quasithin.SimsF5.br_pCoreOf_map (hf : Function.Injective f) (p : ℕ) (X : Subgroup H) :
    pCoreOf p (X.map f) = (pCoreOf p X).map f := by
  let e : ↥X ≃* ↥(X.map f) := X.equivMapOfInjective f hf
  have h1 := LieType.BorelTits.map_pCore_mulEquiv p e
  unfold pCoreOf
  rw [← h1, map_map, map_map]
  congr 1

end CFSG.ComponentClassification.AS81.Sec3

namespace CFSG.CGT.PushingUpLit.BHS

public theorem _root_.CFSG.Quasithin.B610T.TwoBlk.burnsideB610_pCoreOf_le_of_isSubnormal {Γ : Type*} [Group Γ] [Finite Γ] (p : ℕ) [Fact p.Prime]
    {H K : Subgroup Γ} (h : CFSG.Open.IsSubnormal H K) :
    CFSG.Open.pCoreOf p H ≤ CFSG.Open.pCoreOf p K := by
  induction h with
  | refl H => exact le_rfl
  | @step H M K hHM hnorm _ ih =>
    refine le_trans ?_ ih
    refine CFSG.LieType.BorelTits.le_pCoreOf_of_le_normalizer p
      ((CFSG.LieType.BorelTits.pCoreOf_le p H).trans hHM) ?_
      (CFSG.LieType.BorelTits.pCoreOf_isPGroup p H)
    exact ((Subgroup.normal_subgroupOf_iff_le_normalizer hHM).1 hnorm).trans
      (CFSG.LieType.BorelTits.normalizer_le_normalizer_pCoreOf p H)

end CFSG.CGT.PushingUpLit.BHS

namespace CFSG.Quasithin.Ch3E215M
open CFSG.Open

public theorem _root_.CFSG.Quasithin.H13.U3.inf_pCoreOf_le_pCoreOf_of_le {G : Type} [Group G] [Finite G] {X H : Subgroup G} (hXH : X ≤ H) :
    X ⊓ pCoreOf 2 H ≤ pCoreOf 2 X := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine CFSG.LieType.BorelTits.le_pCoreOf_of_le_normalizer 2 inf_le_left (fun x hx => ?_)
    ((CFSG.LieType.BorelTits.pCoreOf_isPGroup 2 H).to_le inf_le_right)
  exact Subgroup.inf_normalizer_le_normalizer_inf
    ⟨Subgroup.le_normalizer hx, CFSG.LieType.BorelTits.le_normalizer_pCoreOf 2 H (hXH hx)⟩

end CFSG.Quasithin.Ch3E215M

namespace CFSG.LocalAnalysis.GLTheoremB.Prop95Iv
open CFSG.Open
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G] {p : ℕ} {M : Subgroup G}

public theorem fam_not_dvd_pCoreOf {M : Subgroup G} {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ¬ p ∣ Nat.card (pCoreOf 2 M) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨k, hk⟩ := (CFSG.LieType.BorelTits.pCoreOf_isPGroup 2 M).exists_card_eq
  rw [hk]
  intro h
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow h))

end CFSG.LocalAnalysis.GLTheoremB.Prop95Iv

namespace CFSG.LocalAnalysis.RankThreeTheoremC
open CFSG.Open
open Subgroup
open scoped MatrixGroups
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem normal_subgroupOf_pCoreOf_two (M : Subgroup G) : ((pCoreOf 2 M).subgroupOf M).Normal := by
  have : (CFSG.Open.pCore 2 M).Normal := CFSG.LieType.BorelTits.pCore_normal 2
  unfold pCoreOf
  rw [Subgroup.subgroupOf, Subgroup.comap_map_eq_self_of_injective M.subtype_injective]
  exact this

end CFSG.LocalAnalysis.RankThreeTheoremC

namespace CFSG.Quasithin.H13.Sec1211Nq
open CFSG.Open
open scoped Pointwise
variable {G : Type} [Group G]

public theorem _root_.CFSG.Quasithin.pCoreOf_le_pCoreOf_sup_of_normalizer [Finite G] {K R : Subgroup G}
    (hRK : R ≤ Subgroup.normalizer (K : Set G)) : pCoreOf 2 K ≤ pCoreOf 2 (K ⊔ R) :=
  CFSG.LieType.BorelTits.le_pCoreOf_of_le_normalizer 2
    ((CFSG.LieType.BorelTits.pCoreOf_le 2 K).trans le_sup_left)
    ((sup_le Subgroup.le_normalizer hRK).trans
      (CFSG.LieType.BorelTits.normalizer_le_normalizer_pCoreOf 2 K))
    (CFSG.LieType.BorelTits.pCoreOf_isPGroup 2 K)

end CFSG.Quasithin.H13.Sec1211Nq

namespace CFSG.Quasithin.SBc
open CFSG.Open
open CFSG.LieType.BorelTits
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G] {L : Subgroup G}

public theorem orderOf_three_not_mem_pCore {x : G} (hxo : orderOf x = 3) : x ∉ pCoreOf 2 L := by
  intro hmem
  obtain ⟨j, hj⟩ := pCoreOf_isPGroup 2 L ⟨x, hmem⟩
  have h2 : x ^ 2 ^ j = 1 := congrArg Subtype.val hj
  have hd1 : orderOf x ∣ 2 ^ j := orderOf_dvd_of_pow_eq_one h2
  rw [hxo] at hd1
  have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three Nat.prime_two).mp
    (Nat.prime_three.dvd_of_dvd_pow hd1)
  omega

end CFSG.Quasithin.SBc

namespace CFSG.ClassicalInvolution.Q3.TL4.ExitTwo.E4
open CFSG
open CFSG.Open
variable {G : Type} [Group G] [Finite G]

end CFSG.ClassicalInvolution.Q3.TL4.ExitTwo.E4

namespace CFSG.GroupTheory.GomiThm45Counterexample
open CFSG.Open
open scoped Pointwise
variable {Ω : Type} [Group Ω] [Finite Ω] {G : Subgroup Ω}

public theorem pCoreOf_le_pCoreOf_g45r {G H : Subgroup Ω} (hQH : pCoreOf 2 G ≤ H)
    (hHG : H ≤ G) : pCoreOf 2 G ≤ pCoreOf 2 H :=
  CFSG.LieType.BorelTits.le_pCoreOf_of_le_normalizer 2 hQH
    (hHG.trans (CFSG.LieType.BorelTits.le_normalizer_pCoreOf 2 G))
    (CFSG.LieType.BorelTits.pCoreOf_isPGroup 2 G)

end CFSG.GroupTheory.GomiThm45Counterexample

namespace CFSG.Quasithin.H13.L32A
open CFSG.Open
open CFSG.LieType.BorelTits
open scoped IsMulCommutative
variable {G : Type} [Group G] [Finite G]

public theorem not_mem_pCoreOf_of_pow_three {H : Subgroup G} {x : G} (hx3 : x ^ 3 = 1)
    (hx1 : x ≠ 1) : x ∉ pCoreOf 2 H := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  intro hxQ
  obtain ⟨k, hk'⟩ := (CFSG.LieType.BorelTits.pCoreOf_isPGroup 2 H) ⟨x, hxQ⟩
  have h2k : x ^ 2 ^ k = 1 := by simpa using congrArg Subtype.val hk'
  have hord : orderOf x = 1 :=
    Nat.eq_one_of_dvd_coprimes (Nat.Coprime.pow_right k (by norm_num : Nat.Coprime 3 2))
      (orderOf_dvd_of_pow_eq_one hx3) (orderOf_dvd_of_pow_eq_one h2k)
  exact hx1 (orderOf_eq_one_iff.mp hord)

end CFSG.Quasithin.H13.L32A

namespace CFSG.LocalAnalysis.GLTheoremB.MovingAround.Prop126b

public theorem not_three_dvd_pCore_two {X : Type} [Group X] [Finite X] :
    ¬ 3 ∣ Nat.card ↥(CFSG.pCore 2 X) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨k, hk⟩ := (CFSG.LieType.BorelTits.pCore_isPGroup 2 (G := X)).exists_card_eq
  rw [hk]
  exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).1
    (Nat.Coprime.pow_right k (by norm_num))

end CFSG.LocalAnalysis.GLTheoremB.MovingAround.Prop126b

namespace CFSG.Quasithin.H13.NQS134
open Subgroup
open CFSG.Open
open CFSG.LieType.BorelTits
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.Quasithin.H13.kzPCoreCentralizerNeBot_kz3 {z : G} (hz1 : z ≠ 1) (hz2 : z ^ 2 = 1) :
    pCoreOf 2 (centralizer ({z} : Set G)) ≠ ⊥ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  intro hbot
  have hzmem : z ∈ centralizer ({z} : Set G) := mem_centralizer_singleton_iff.mpr rfl
  have hp : IsPGroup 2 (zpowers z) := by
    have hc : Nat.card (zpowers z) = 2 ^ 1 := by
      rw [Nat.card_zpowers, pow_one]
      exact orderOf_eq_prime hz2 hz1
    exact IsPGroup.of_card hc
  have hN : centralizer ({z} : Set G) ≤ normalizer ((zpowers z : Subgroup G) : Set G) := by
    intro y hy
    refine Subgroup.centralizer_le_normalizer _ ?_
    rw [mem_centralizer_iff]
    intro w hw
    obtain ⟨k, rfl⟩ := mem_zpowers_iff.mp hw
    exact ((Commute.zpow_left (mem_centralizer_singleton_iff.mp hy).symm k).symm).eq.symm
  have hle : zpowers z ≤ pCoreOf 2 (centralizer ({z} : Set G)) :=
    le_pCoreOf_of_le_normalizer 2 (zpowers_le.mpr hzmem) hN hp
  rw [hbot, le_bot_iff, zpowers_eq_bot] at hle
  exact hz1 hle

end CFSG.Quasithin.H13.NQS134

namespace CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8
open CFSG.Open
open Subgroup
open scoped commutatorElement

public theorem k89o2_pCoreOf_eq_bot_of_not_dvd {G : Type} [Group G] [Finite G] {p : ℕ}
    (hp : p.Prime) {I : Subgroup G} (h : ¬ p ∣ Nat.card ↥I) : pCoreOf p I = ⊥ := by
  have : Fact p.Prime := ⟨hp⟩
  have hpg : IsPGroup p (pCoreOf p I) := CFSG.LieType.BorelTits.pCoreOf_isPGroup p I
  obtain ⟨n, hn⟩ := (IsPGroup.iff_card).mp hpg
  have hdvd : p ^ n ∣ Nat.card ↥I := by
    rw [← hn]
    exact Subgroup.card_dvd_of_le (CFSG.LieType.BorelTits.pCoreOf_le p I)
  have hn0 : n = 0 := by
    by_contra hn0
    have hpos : 0 < n := Nat.pos_of_ne_zero hn0
    exact h ((dvd_pow_self p (Nat.pos_iff_ne_zero.mp hpos)).trans hdvd)
  rw [Subgroup.eq_bot_iff_card, hn, hn0, pow_zero]

end CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8

namespace CFSG.Quasithin.Vol2.Ch11.SecA.BK11
open CFSG.Open
variable {S : Type} [Group S] {B : Subgroup S}

end CFSG.Quasithin.Vol2.Ch11.SecA.BK11

namespace CFSG.Quasithin.S153E56e
open CFSG.Open
open CFSG.LieType.BorelTits
open scoped commutatorElement Pointwise
variable {G : Type} [Group G] [Finite G]

public theorem R_two_pow (J : Subgroup G) {x : G} (hx : x ∈ pCoreOf 2 J) : ∃ k : ℕ, x ^ 2 ^ k = 1 := by
  obtain ⟨k, hk⟩ := pCoreOf_isPGroup 2 J ⟨x, hx⟩
  exact ⟨k, congrArg Subtype.val hk⟩

end CFSG.Quasithin.S153E56e

namespace CFSG.Quasithin.H13.A6.L32HatC3
open CFSG.Open
open CFSG.LieType.BorelTits
variable {G : Type} [Group G] [Finite G]

public theorem two_pow_of_mem_pCoreOf {K : Subgroup G} {x : G} (hx : x ∈ pCoreOf 2 K) :
    ∃ j : ℕ, x ^ 2 ^ j = 1 := by
  obtain ⟨j, hj⟩ := pCoreOf_isPGroup 2 K ⟨x, hx⟩
  exact ⟨j, by simpa using congrArg Subtype.val hj⟩

end CFSG.Quasithin.H13.A6.L32HatC3

namespace CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8

public theorem odd_card_center_of_pCoreOf_two_eq_bot {G : Type} [Group G] [Finite G]
    {X : Subgroup G} (hO2 : CFSG.Open.pCoreOf 2 X = ⊥) :
    Odd (Nat.card (Subgroup.center ↥X)) := by
  rw [← Nat.not_even_iff_odd]
  intro heven
  have hdvd : 2 ∣ Nat.card (Subgroup.center ↥X) := even_iff_two_dvd.mp heven
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' 2 (G := Subgroup.center ↥X) hdvd
  have hzne : (z : ↥X) ≠ 1 := by
    intro h1
    have hone : orderOf (z : ↥X) = 1 := orderOf_eq_one_iff.mpr h1
    rw [Subgroup.orderOf_coe, hz] at hone
    norm_num at hone
  let zx : Subgroup ↥X := Subgroup.zpowers (z : ↥X)
  have hzxcen : zx ≤ Subgroup.center ↥X := Subgroup.zpowers_le.mpr z.2
  have : zx.Normal := Subgroup.normal_of_le_center hzxcen
  have hzxp : IsPGroup 2 zx := IsPGroup.of_card (n := 1) (by
    rw [show Nat.card ↥zx = orderOf (z : ↥X) from Nat.card_zpowers _, Subgroup.orderOf_coe, hz]
    norm_num)
  have hzxle : zx ≤ CFSG.pCore 2 ↥X :=
    CFSG.LieType.BorelTits.le_pCore 2 (inferInstance : zx.Normal) hzxp
  have hpbot : CFSG.pCore 2 ↥X = ⊥ := by
    have hle : CFSG.pCore 2 ↥X ≤ X.subtype.ker :=
      (Subgroup.map_eq_bot_iff (CFSG.pCore 2 ↥X)).mp (by simpa [CFSG.Open.pCoreOf] using hO2)
    simpa using hle
  have hmem : (z : ↥X) ∈ (⊥ : Subgroup ↥X) :=
    (hzxle.trans (le_of_eq hpbot)) (Subgroup.mem_zpowers (z : ↥X))
  exact hzne (by simpa using hmem)

end CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8

namespace CFSG.Quasithin.H13.L14413
open CFSG.Open
open scoped IsMulCommutative
variable {G : Type} [Group G] [Finite G]

public theorem card_of_relIndex_three {Y : Subgroup G} (hY : (pCoreOf 2 Y).relIndex Y = 3) :
    ∃ m : ℕ, Nat.card Y = 3 * 2 ^ m := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨m, hm⟩ := (CFSG.LieType.BorelTits.pCoreOf_isPGroup 2 Y).exists_card_eq
  have h := Subgroup.relIndex_mul_card (pCoreOf 2 Y) Y
  rw [inf_eq_left.mpr (CFSG.LieType.BorelTits.pCoreOf_le 2 Y), hY, hm] at h
  exact ⟨m, h.symm⟩

end CFSG.Quasithin.H13.L14413

namespace CFSG.Quasithin.L139L42
open CFSG.Open (pCoreOf)
variable {Q : Type} [Group Q]

public theorem mem_pCoreOf_subgroupOf_iff {K B : Subgroup Q} (hBK : B ≤ K) (x : ↥K) :
    x ∈ pCoreOf 2 (B.subgroupOf K) ↔ (x : Q) ∈ pCoreOf 2 B := by
  set φ : ↥(B.subgroupOf K) ≃* ↥B := Subgroup.subgroupOfEquivOfLe hBK with hφ
  have hmap := CFSG.LieType.BorelTits.map_pCore_mulEquiv 2 φ
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨φ y, ?_, rfl⟩
    rw [← hmap]
    exact ⟨y, hy, rfl⟩
  · rintro ⟨y, hy, hyx⟩
    rw [← hmap] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    refine ⟨z, hz, ?_⟩
    apply Subtype.ext
    exact hyx

end CFSG.Quasithin.L139L42

namespace CFSG.Quasithin.Kleidman.ThreeLocal
open CFSG.Open
open CFSG.LieType.BorelTits
variable {G : Type} [Group G] {z : G}

public theorem _root_.CFSG.Quasithin.H13.Sec1216Gen.Ctx0.Qv_normal {y g : G} (hy : y ∈ Subgroup.centralizer ({z} : Set G))
    (hg : g ∈ pCoreOf 2 (Subgroup.centralizer ({z} : Set G))) :
    y * g * y⁻¹ ∈ pCoreOf 2 (Subgroup.centralizer ({z} : Set G)) :=
  (Subgroup.mem_normalizer_iff.mp (le_normalizer_pCoreOf 2 _ hy) g).mp hg

end CFSG.Quasithin.Kleidman.ThreeLocal

namespace CFSG.LocalAnalysis.RankFourTheoremC.PEmpty.FongSporLocal
open CFSG.Open
open Subgroup

end CFSG.LocalAnalysis.RankFourTheoremC.PEmpty.FongSporLocal

namespace CFSG.ASVolI
open CFSG.Open

public theorem burnsideF4b_le_normalizer_pCoreOf {E : Type} [Group E] (p : ℕ) {Gp : Subgroup E}
    (hN : Gp.Normal) (M : Subgroup E) : M ≤ Subgroup.normalizer (pCoreOf p (Gp ⊓ M) : Set E) := by
  have hchar : (CFSG.pCore p ↥(Gp ⊓ M)).Characteristic :=
    CFSG.LieType.BorelTits.pCore_characteristic p
  have h1 := Holt.General.NoRelevant.normalizer_le_normalizer_map
    (M := Gp ⊓ M) (CFSG.pCore p ↥(Gp ⊓ M))
  have h2 : M ≤ Subgroup.normalizer ((Gp ⊓ M : Subgroup E) : Set E) := by
    intro a ha
    rw [Subgroup.mem_normalizer_iff]
    intro x
    constructor
    · rintro ⟨hx1, hx2⟩
      exact ⟨hN.conj_mem x hx1 a, M.mul_mem (M.mul_mem ha hx2) (M.inv_mem ha)⟩
    · rintro ⟨hx1, hx2⟩
      refine ⟨?_, ?_⟩
      · have := hN.conj_mem _ hx1 a⁻¹
        simpa [mul_assoc] using this
      · have := M.mul_mem (M.mul_mem (M.inv_mem ha) hx2) ha
        simpa [mul_assoc] using this
  exact fun a ha => h1 (h2 ha)

end CFSG.ASVolI

namespace CFSG.ASVolI
open CFSG.Open

public theorem burnsideF48_pCoreOf_conj {E : Type} [Group E] {p : ℕ} {H : Subgroup E} {g q : E}
    (hg : g ∈ H) (hq : q ∈ pCoreOf p H) : g * q * g⁻¹ ∈ pCoreOf p H := by
  obtain ⟨q₀, hq₀, rfl⟩ := hq
  have : (CFSG.pCore p ↥H).Normal := CFSG.LieType.BorelTits.pCore_normal p
  exact ⟨⟨g, hg⟩ * q₀ * ⟨g, hg⟩⁻¹, (inferInstance : (CFSG.pCore p ↥H).Normal).conj_mem q₀ hq₀ ⟨g, hg⟩,
    by simp⟩

end CFSG.ASVolI

namespace CFSG.LocalAnalysis.UniquenessCase.UC22.P22k2
open CFSG.Open
open Subgroup
open CFSG.LieType.BorelTits
variable {G : Type} [Group G] [Finite G]

public theorem s3_pCoreOf_eq_inf {P H : Subgroup G} (hHP : H ≤ P) (hHn : P ≤ normalizer (H : Set G)) :
    pCoreOf 2 H = H ⊓ pCoreOf 2 P := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  apply le_antisymm
  · refine le_inf (pCoreOf_le 2 H) ?_
    exact le_pCoreOf_of_le_normalizer 2 ((pCoreOf_le 2 H).trans hHP)
      (hHn.trans (normalizer_le_normalizer_pCoreOf 2 H)) (pCoreOf_isPGroup 2 H)
  · refine le_pCoreOf_of_le_normalizer 2 inf_le_left ?_
      ((pCoreOf_isPGroup 2 P).to_le inf_le_right)
    intro g hg
    exact Subgroup.inf_normalizer_le_normalizer_inf
      ⟨Subgroup.le_normalizer hg, le_normalizer_pCoreOf 2 P (hHP hg)⟩

end CFSG.LocalAnalysis.UniquenessCase.UC22.P22k2

namespace CFSG.Quasithin.H13.L14331
open CFSG.Open

public theorem map_pCoreOf_subgroupOf' {G : Type*} [Group G] {I X : Subgroup G} (hXI : X ≤ I) :
    (pCoreOf 2 (X.subgroupOf I)).map I.subtype = pCoreOf 2 X := by
  set e : ↥(X.subgroupOf I) ≃* ↥X := Subgroup.subgroupOfEquivOfLe hXI
  have h := CFSG.LieType.BorelTits.map_pCore_mulEquiv 2 e
  unfold pCoreOf
  rw [Subgroup.map_map, ← h, Subgroup.map_map]
  rfl

end CFSG.Quasithin.H13.L14331

namespace CFSG.Quasithin.H13

public theorem map_normal_two_le_pCore_cov {X Y : Type} [Group X] [Group Y] (f : X →* Y)
    (hf : Function.Surjective f) (N : Subgroup X) [N.Normal] (hN : IsPGroup 2 N) :
    N.map f ≤ CFSG.pCore 2 Y :=
  CFSG.LieType.BorelTits.le_pCore 2 (Subgroup.Normal.map ‹N.Normal› f hf) (hN.map f)

end CFSG.Quasithin.H13

namespace CFSG.Quasithin.H13.A6
open CFSG.Open
variable {G : Type} [Group G] [Finite G] {T : Subgroup G} {L : Subgroup G}

public theorem _root_.CFSG.Quasithin.H13.U3.pCoreOf_le_pCoreOf_sup_of_le (hTN : T ≤ Subgroup.normalizer (L : Set G)) :
    pCoreOf 2 L ≤ pCoreOf 2 (L ⊔ T) :=
  CFSG.LieType.BorelTits.le_pCoreOf_of_le_normalizer 2
    ((CFSG.LieType.BorelTits.pCoreOf_le 2 L).trans le_sup_left)
    (sup_le (CFSG.LieType.BorelTits.le_normalizer_pCoreOf 2 L)
      (hTN.trans (CFSG.LieType.BorelTits.normalizer_le_normalizer_pCoreOf 2 L)))
    (CFSG.LieType.BorelTits.pCoreOf_isPGroup 2 L)

end CFSG.Quasithin.H13.A6

namespace CFSG.Quasithin.EmptyFaithfulMultiple.L1547
open CFSG.Open
open CFSG.LieType.BorelTits
variable {G : Type*} [Group G] [Finite G]

omit [Finite G] in
public theorem pCoreOf_eq_self {p : ℕ} {Y : Subgroup G} (hY : IsPGroup p Y) : pCoreOf p Y = Y := by
  refine le_antisymm (pCoreOf_le p Y) fun y hy => ?_
  have htop : (⊤ : Subgroup Y) ≤ CFSG.Open.pCore p Y :=
    le_pCore p Subgroup.normal_top (hY.of_equiv Subgroup.topEquiv.symm)
  exact ⟨⟨y, hy⟩, htop (Subgroup.mem_top _), rfl⟩

end CFSG.Quasithin.EmptyFaithfulMultiple.L1547

namespace CFSG.Quasithin.Background.Harris.CaseClassificationAndDescent.TwoComp.TensorAux

public theorem not_isQuasisimple_of_comm {G : Type*} [Group G] (hc : ∀ x y : G, x * y = y * x) :
    ¬ CFSG.Open.IsQuasisimple G := by
  rintro ⟨-, hs⟩
  obtain ⟨x, y, hxy⟩ := exists_pair_ne (G ⧸ Subgroup.center G)
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
  apply hxy
  rw [QuotientGroup.eq]
  exact Subgroup.mem_center_iff.2 fun g => hc _ _

end CFSG.Quasithin.Background.Harris.CaseClassificationAndDescent.TwoComp.TensorAux

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo

public theorem s16h_nontrivial_of_isQuasisimple {X : Type} [Group X]
    (h : CFSG.Open.IsQuasisimple X) : Nontrivial X := by
  have : Nontrivial (X ⧸ Subgroup.center X) := h.2.toNontrivial
  exact (QuotientGroup.mk'_surjective (Subgroup.center X)).nontrivial

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.Quasithin.Ch3E213M.P6E
open CFSG.Open

public theorem _root_.CFSG.Quasithin.Ch3E213M.inf_pCoreOf_le' {G : Type} [Group G] [Finite G] {H X V : Subgroup G} (hXH : X ≤ H)
    (hVX : V ≤ X) : V ⊓ pCoreOf 2 H ≤ pCoreOf 2 X := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine le_trans (le_inf inf_le_right (inf_le_left.trans hVX))
    (CFSG.LieType.BorelTits.le_pCoreOf_of_le_normalizer 2 inf_le_right ?_
      ((CFSG.LieType.BorelTits.pCoreOf_isPGroup 2 H).to_le inf_le_left))
  exact (le_inf (hXH.trans (CFSG.LieType.BorelTits.le_normalizer_pCoreOf 2 H))
    Subgroup.le_normalizer).trans Subgroup.inf_normalizer_le_normalizer_inf

end CFSG.Quasithin.Ch3E213M.P6E

namespace CFSG.LocalAnalysis.WeakClosure81
open CFSG.Open
open Subgroup
open scoped Pointwise
variable {G : Type} [Group G] [Finite G]

public theorem pCoreOf_inf_le_pCoreOf_of_le' {K H : Subgroup G} (hKH : K ≤ H) :
    pCoreOf 2 H ⊓ K ≤ pCoreOf 2 K := by
  refine CFSG.LieType.BorelTits.le_pCoreOf_of_le_normalizer 2 inf_le_right ?_ ?_
  · intro x hx
    have hxH : x ∈ H := hKH hx
    have h1 : x ∈ Subgroup.normalizer (pCoreOf 2 H : Set G) :=
      CFSG.LieType.BorelTits.normalizer_le_normalizer_pCoreOf 2 H (Subgroup.le_normalizer hxH)
    have h2 : x ∈ Subgroup.normalizer (K : Set G) := Subgroup.le_normalizer hx
    rw [Subgroup.mem_normalizer_iff] at h1 h2 ⊢
    intro y
    rw [Subgroup.mem_inf, Subgroup.mem_inf, h1 y, h2 y]
  · exact (CFSG.LieType.BorelTits.pCoreOf_isPGroup 2 H).to_le inf_le_left

end CFSG.LocalAnalysis.WeakClosure81

namespace CFSG.LocalAnalysis.UniquenessCase.UC22.MinDegLow

public theorem three_not_dvd_ordSuzuki_two_pow {f : ℕ} (hf : Odd f) :
    ¬ 3 ∣ CFSG.Open.ordSuzuki (2 ^ f) := by
  obtain ⟨k, rfl⟩ := hf
  set q := 2 ^ (2 * k + 1) with hqdef
  have hq : q % 3 = 2 := by
    rw [hqdef, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]
    norm_num
  have hq2 : q ^ 2 % 3 = 1 := by
    rw [Nat.pow_mod, hq]
  have hq21 : (q ^ 2 + 1) % 3 = 2 := by
    rw [Nat.add_mod, hq2]
  have hq1 : (q - 1) % 3 = 1 := by
    rw [← Nat.mod_sub_of_le (n := 3) (a := q) (b := 1) (by omega)]
    omega
  have hprod : q ^ 2 * (q ^ 2 + 1) * (q - 1) % 3 = 2 := by
    simp only [Nat.mul_mod, Nat.mod_mod, hq2, hq21, hq1]
  intro h
  unfold CFSG.Open.ordSuzuki at h
  have h0 := Nat.dvd_iff_mod_eq_zero.mp h
  rw [hprod] at h0
  norm_num at h0

end CFSG.LocalAnalysis.UniquenessCase.UC22.MinDegLow

namespace CFSG.Quasithin.H13.L32A
open CFSG.Open
open CFSG.LieType.BorelTits
variable {G : Type} [Group G]

public theorem _root_.CFSG.Quasithin.S152Y.pCoreOf_eq_inf_of_normalizer [Finite G] {Y H : Subgroup G} (hYH : Y ≤ H)
    (hHY : H ≤ Subgroup.normalizer (Y : Set G)) : pCoreOf 2 Y = Y ⊓ pCoreOf 2 H := by
  apply le_antisymm
  · refine le_inf (pCoreOf_le 2 Y) ?_
    refine le_pCoreOf_of_le_normalizer 2 ((pCoreOf_le 2 Y).trans hYH) ?_ (pCoreOf_isPGroup 2 Y)
    exact hHY.trans (normalizer_le_normalizer_pCoreOf 2 Y)
  · refine le_pCoreOf_of_le_normalizer 2 inf_le_left ?_
      ((pCoreOf_isPGroup 2 H).to_le inf_le_right)
    intro g hg
    have hgH : g ∈ Subgroup.normalizer (pCoreOf 2 H : Set G) := le_normalizer_pCoreOf 2 H (hYH hg)
    rw [Subgroup.mem_normalizer_iff]
    intro x
    constructor
    · rintro ⟨hxY, hxH⟩
      exact ⟨(Subgroup.mem_normalizer_iff.mp (hHY (hYH hg)) x).mp hxY,
        (Subgroup.mem_normalizer_iff.mp hgH x).mp hxH⟩
    · rintro ⟨hxY, hxH⟩
      exact ⟨(Subgroup.mem_normalizer_iff.mp (hHY (hYH hg)) x).mpr hxY,
        (Subgroup.mem_normalizer_iff.mp hgH x).mpr hxH⟩

end CFSG.Quasithin.H13.L32A

namespace CFSG.Quasithin.EmptyFaithfulMultiple
open CFSG.Open
open CFSG.LieType.BorelTits
open scoped Pointwise commutatorElement
variable {G : Type*} [Group G] [Finite G]

public theorem _root_.CFSG.Quasithin.F7.pCoreOf_mono_of_le_normalizer {X K : Subgroup G} (hXK : X ≤ K)
    (hKX : K ≤ Subgroup.normalizer (X : Set G)) : pCoreOf 2 X ≤ pCoreOf 2 K := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact le_pCoreOf_of_le_normalizer 2 ((pCoreOf_le 2 X).trans hXK)
    (hKX.trans (normalizer_le_normalizer_pCoreOf 2 X)) (pCoreOf_isPGroup 2 X)

end CFSG.Quasithin.EmptyFaithfulMultiple

namespace CFSG.RankThree.PartTwo.Sec20.Res6
open CFSG
variable {G : Type} [Group G] [Finite G] {K : Subgroup G} {T : Subgroup G}

public theorem inf_pCoreOf_sup_eq {K T : Subgroup G} (hTK : T ≤ Subgroup.normalizer (K : Set G)) :
    K ⊓ CFSG.Open.pCoreOf 2 (K ⊔ T) = CFSG.Open.pCoreOf 2 K := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hXK : K ⊔ T ≤ Subgroup.normalizer (K : Set G) := sup_le Subgroup.le_normalizer hTK
  apply le_antisymm
  · refine CFSG.LieType.BorelTits.le_pCoreOf_of_le_normalizer 2 inf_le_left (fun k hk => ?_)
      ((CFSG.LieType.BorelTits.pCoreOf_isPGroup 2 _).to_le inf_le_right)
    exact LocalAnalysis.WeakClosure81.seven_twelve_root_mem_normalizer_inf (Subgroup.le_normalizer hk)
      (CFSG.LieType.BorelTits.le_normalizer_pCoreOf 2 (K ⊔ T) (Subgroup.mem_sup_left hk))
  · refine le_inf (CFSG.LieType.BorelTits.pCoreOf_le 2 K) ?_
    exact CFSG.LieType.BorelTits.le_pCoreOf_of_le_normalizer 2
      ((CFSG.LieType.BorelTits.pCoreOf_le 2 K).trans le_sup_left)
      (hXK.trans (CFSG.LieType.BorelTits.normalizer_le_normalizer_pCoreOf 2 K))
      (CFSG.LieType.BorelTits.pCoreOf_isPGroup 2 K)

end CFSG.RankThree.PartTwo.Sec20.Res6

namespace CFSG.Quasithin.F6.GoldPair
open CFSG.Open
open CFSG.LieType.BorelTits
variable {D : Type*} [Group D]

public theorem _root_.CFSG.QuasithinUnique.B113Lie.pCoreOf_top_eq_pCore' : pCoreOf 2 (⊤ : Subgroup D) = Open.pCore 2 D := by
  unfold pCoreOf
  exact map_pCore_mulEquiv 2 (Subgroup.topEquiv : (⊤ : Subgroup D) ≃* D)

end CFSG.Quasithin.F6.GoldPair

namespace CFSG.ASVolI
open CFSG.Open

public theorem burnsideF4b_Qbar_normal {E : Type} [Group E] (p : ℕ) {Gp : Subgroup E}
    (hN : Gp.Normal) (M : Subgroup E) : ((pCoreOf p (Gp ⊓ M)).subgroupOf M).Normal := by
  have hle : pCoreOf p (Gp ⊓ M) ≤ M :=
    (CFSG.LieType.BorelTits.pCoreOf_le p (Gp ⊓ M)).trans inf_le_right
  exact (Subgroup.normal_subgroupOf_iff_le_normalizer hle).mpr
    (burnsideF4b_le_normalizer_pCoreOf p hN M)

end CFSG.ASVolI

namespace CFSG.ClassicalInvolution.Q3.TL4

public theorem _root_.CFSG.LocalAnalysis.GLTheoremA.HSubT.gu4_center_eq_bot_of_simple {S : Type} [Group S] [IsSimpleGroup S]
    (hq : CFSG.Open.IsQuasisimple S) : Subgroup.center S = ⊥ := by
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center S) with h | h
  · exact h
  · exfalso
    have := hq.2
    obtain ⟨a, b, hab⟩ := exists_pair_ne (S ⧸ Subgroup.center S)
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective b
    exact hab (QuotientGroup.eq.2 (by rw [h]; exact Subgroup.mem_top _))

end CFSG.ClassicalInvolution.Q3.TL4

namespace CFSG.Quasithin.C58
open CFSG.Open
open Subgroup
universe u v
variable {X : Type u} [Group X] {G : Type v} [Group G] {f : X →* G}

public theorem pCoreOf_map_of_injective (hf : Function.Injective f) (p : ℕ) (L : Subgroup X) :
    pCoreOf p (L.map f) = (pCoreOf p L).map f := by
  set e : ↥L ≃* ↥(L.map f) := L.equivMapOfInjective f hf
  have h := CFSG.LieType.BorelTits.map_pCore_mulEquiv p e
  have hc : (L.map f).subtype.comp e.toMonoidHom = f.comp L.subtype := by
    ext x; rfl
  unfold pCoreOf
  rw [← h, Subgroup.map_map, hc, ← Subgroup.map_map]

end CFSG.Quasithin.C58

namespace CFSG.Quasithin.S152Y
open CFSG.Open
open CFSG.LieType.BorelTits
open scoped commutatorElement Pointwise
variable {G : Type} [Group G] [Finite G]

public theorem commutator_pCore_le {K R : Subgroup G} (hR : R ≤ Subgroup.normalizer (K : Set G)) :
    ⁅pCoreOf 2 (K ⊔ R), K⁆ ≤ pCoreOf 2 K := by
  have hKR : K ⊔ R ≤ Subgroup.normalizer (K : Set G) := sup_le Subgroup.le_normalizer hR
  have hKP : K ≤ Subgroup.normalizer (pCoreOf 2 (K ⊔ R) : Set G) := fun k hk =>
    le_normalizer_pCoreOf 2 (K ⊔ R) ((le_sup_left : K ≤ K ⊔ R) hk)
  have hPK : pCoreOf 2 (K ⊔ R) ≤ Subgroup.normalizer (K : Set G) := fun p hp =>
    hKR (pCoreOf_le 2 _ hp)
  have h1 : ⁅pCoreOf 2 (K ⊔ R), K⁆ ≤ pCoreOf 2 (K ⊔ R) :=
    Subgroup.le_normalizer_iff_commutator_le_left.mp hKP
  have h2 : ⁅pCoreOf 2 (K ⊔ R), K⁆ ≤ K := by
    rw [Subgroup.commutator_comm]
    exact Subgroup.le_normalizer_iff_commutator_le_left.mp hPK
  have h3 : pCoreOf 2 (K ⊔ R) ⊓ K ≤ pCoreOf 2 K :=
    le_pCoreOf_of_le_normalizer 2 inf_le_right
      (fun k hk => Subgroup.inf_normalizer_le_normalizer_inf ⟨hKP hk, Subgroup.le_normalizer hk⟩)
      ((pCoreOf_isPGroup 2 (K ⊔ R)).to_le inf_le_left)
  exact (le_inf h1 h2).trans h3

end CFSG.Quasithin.S152Y

namespace CFSG.Quasithin.Vol2.Ch10.SecB
open CFSG.Open
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem mem_pCoreOf_centralizer {v : G} (hv : IsPGroup 2 (Subgroup.zpowers v)) :
    v ∈ pCoreOf 2 (Subgroup.centralizer ({v} : Set G)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hle : Subgroup.zpowers v ≤ Subgroup.centralizer ({v} : Set G) := by
    rw [Subgroup.zpowers_le]
    exact Subgroup.mem_centralizer_singleton_iff.mpr rfl
  have hnorm : Subgroup.centralizer ({v} : Set G) ≤
      Subgroup.normalizer (Subgroup.zpowers v : Set G) := by
    have h1 : Subgroup.centralizer ({v} : Set G) =
        Subgroup.centralizer (Subgroup.zpowers v : Set G) := by
      rw [Subgroup.zpowers_eq_closure, Subgroup.centralizer_closure]
    rw [h1]
    exact Subgroup.centralizer_le_normalizer _
  exact CFSG.LieType.BorelTits.le_pCoreOf_of_le_normalizer 2 hle hnorm hv
    (Subgroup.mem_zpowers v)

end CFSG.Quasithin.Vol2.Ch10.SecB

namespace CFSG.Quasithin.H13.KGInsp
open CFSG.Open
variable {X : Type} [Group X]

public theorem _root_.CFSG.Quasithin.H13.kzPCoreOfConj_kz3 {N : Subgroup X} {g x : X} (hg : g ∈ N) (hx : x ∈ pCoreOf 2 N) :
    g * x * g⁻¹ ∈ pCoreOf 2 N :=
  (Subgroup.mem_normalizer_iff.mp (CFSG.LieType.BorelTits.le_normalizer_pCoreOf 2 N hg) x).mp hx

end CFSG.Quasithin.H13.KGInsp

namespace CFSG.Quasithin.C24Pf
open CFSG.Open
open CFSG.LieType.BorelTits
variable {G : Type} [Group G] [Finite G]

public theorem inf_pCoreOf_le {H K : Subgroup G} (hKH : K ≤ H) : K ⊓ pCoreOf 2 H ≤ pCoreOf 2 K := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine le_pCoreOf_of_le_normalizer 2 inf_le_left (fun k hk => ?_)
    ((pCoreOf_isPGroup 2 H).to_le inf_le_right)
  exact Subgroup.inf_normalizer_le_normalizer_inf
    ⟨Subgroup.le_normalizer hk, le_normalizer_pCoreOf 2 H (hKH hk)⟩

end CFSG.Quasithin.C24Pf

namespace CFSG.Quasithin.H13.NQCore
open Subgroup
open CFSG.Open
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem pCoreOf_ne_bot_of_isTwoLocal {H : Subgroup G} (hH : IsTwoLocal H) : pCoreOf 2 H ≠ ⊥ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨P, hP1, hP2, rfl⟩ := hH
  intro hbot
  apply hP1
  have hle : P ≤ pCoreOf 2 (normalizer (P : Set G)) :=
    CFSG.LieType.BorelTits.le_pCoreOf_of_le_normalizer 2 le_normalizer le_rfl hP2
  exact le_bot_iff.mp (hbot ▸ hle)

end CFSG.Quasithin.H13.NQCore

namespace CFSG.Quasithin.H13.Sec53F
open CFSG.Open
variable {X : Type} {Y : Type} [Group X] [Group Y]

public theorem mem_pCoreOf_iff_of_equiv {A : Subgroup X} {C : Subgroup Y} (e : ↥A ≃* ↥C) (a : ↥A) :
    (a : X) ∈ pCoreOf 2 A ↔ ((e a : ↥C) : Y) ∈ pCoreOf 2 C := by
  unfold pCoreOf
  rw [show (a : X) = A.subtype a from rfl, show ((e a : ↥C) : Y) = C.subtype (e a) from rfl,
    Subgroup.mem_map_iff_mem A.subtype_injective, Subgroup.mem_map_iff_mem C.subtype_injective,
    ← CFSG.LieType.BorelTits.map_pCore_mulEquiv 2 e]
  exact (Subgroup.mem_map_iff_mem e.injective).symm

end CFSG.Quasithin.H13.Sec53F

namespace CFSG.LocalAnalysis.UniquenessCase.UC22.F09
open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem normalizer_le_normalizer_of_char {C S : Subgroup G} (hCS : C ≤ S)
    (hchar : (C.subgroupOf S).Characteristic) :
    normalizer (S : Set G) ≤ normalizer (C : Set G) := by
  have := hchar
  have := Holt.General.NoRelevant.normalizer_le_normalizer_map (C.subgroupOf S)
  rwa [subgroupOf_map_subtype, inf_eq_left.2 hCS] at this

end CFSG.LocalAnalysis.UniquenessCase.UC22.F09

namespace CFSG.Quasithin.E1.ThinA5
open CFSG.Open
variable {G : Type} [Group G] [Finite G] {H : Subgroup G} {K : Subgroup G}

public theorem mem_pCore_of_mem_pCoreOf (hKH : K ≤ H) (k : ↥K) (hk : (k : G) ∈ pCoreOf 2 H) :
    k ∈ CFSG.pCore 2 ↥K := by
  have hn : ((pCoreOf 2 H ⊓ K).subgroupOf K).Normal := by
    rw [Subgroup.normal_subgroupOf_iff_le_normalizer inf_le_right]
    intro g hg
    rw [Subgroup.mem_normalizer_iff]
    intro x
    have h1 := Subgroup.mem_normalizer_iff.mp
      (CFSG.LieType.BorelTits.le_normalizer_pCoreOf 2 H (hKH hg)) x
    constructor
    · rintro ⟨hxQ, hxK⟩
      exact ⟨h1.mp hxQ, K.mul_mem (K.mul_mem hg hxK) (K.inv_mem hg)⟩
    · rintro ⟨hxQ, hxK⟩
      refine ⟨h1.mpr hxQ, ?_⟩
      have := K.mul_mem (K.mul_mem (K.inv_mem hg) hxK) hg
      simpa [mul_assoc] using this
  have hp : IsPGroup 2 ↥((pCoreOf 2 H ⊓ K).subgroupOf K) :=
    (CFSG.LieType.BorelTits.pCoreOf_isPGroup 2 H).to_le inf_le_left |>.of_equiv
      (Subgroup.subgroupOfEquivOfLe (inf_le_right : pCoreOf 2 H ⊓ K ≤ K)).symm
  exact CFSG.LieType.BorelTits.le_pCore 2 hn hp (show k ∈ (pCoreOf 2 H ⊓ K).subgroupOf K from
    ⟨hk, k.2⟩)

end CFSG.Quasithin.E1.ThinA5

namespace CFSG.Quasithin
open CFSG.Open
open CFSG.LieType.BorelTits
open scoped Pointwise
variable {G : Type*} [Group G]

public theorem _root_.CFSG.Quasithin.F6.GoldAmL.pCoreOf_top_eq (p : ℕ) : pCoreOf p (⊤ : Subgroup G) = CFSG.Open.pCore p G := by
  unfold pCoreOf
  rw [← map_pCore_mulEquiv p (Subgroup.topEquiv (G := G)).symm, Subgroup.map_map]
  have : (Subgroup.subtype ⊤).comp (Subgroup.topEquiv (G := G)).symm.toMonoidHom =
      MonoidHom.id G := by
    ext x; rfl
  rw [this, Subgroup.map_id]

end CFSG.Quasithin

namespace CFSG.AGLEmbedding.SubnormalCommute
open CFSG.Open
open Subgroup
variable {Y : Type} [Group Y] [Finite Y]

public theorem le_pCoreOf_of_isSubnormal {p : ℕ} [Fact p.Prime] {X H : Subgroup Y}
    (h : IsSubnormal X H) (hX : IsPGroup p X) : X ≤ pCoreOf p H := by
  suffices key : ∀ Z : Subgroup Y, IsPGroup p Z → Z ≤ X → X ≤ normalizer (Z : Set Y) →
      Z ≤ pCoreOf p H from key X hX le_rfl le_normalizer
  clear hX
  induction h with
  | refl K =>
    intro Z hZ hZK hKN
    exact CFSG.LieType.BorelTits.le_pCoreOf_of_le_normalizer p hZK hKN hZ
  | @step Mb M1 Ktop hMM1 hnorm _ ih =>
    intro Z hZ hZM hMN
    have hZZ : Z ≤ pCoreOf p Mb :=
      CFSG.LieType.BorelTits.le_pCoreOf_of_le_normalizer p hZM hMN hZ
    have hM1 : M1 ≤ normalizer (pCoreOf p Mb : Set Y) :=
      ((normal_subgroupOf_iff_le_normalizer hMM1).1 hnorm).trans
        (CFSG.LieType.BorelTits.normalizer_le_normalizer_pCoreOf p Mb)
    exact hZZ.trans (ih _ (CFSG.LieType.BorelTits.pCoreOf_isPGroup p Mb)
      ((CFSG.LieType.BorelTits.pCoreOf_le p Mb).trans hMM1) hM1)

end CFSG.AGLEmbedding.SubnormalCommute

namespace CFSG.Quasithin.H13.NQCore
open Subgroup
open CFSG.Open
variable {B : Type*} {G : Type*} [Group B] [Group G] {φ : B →* G}

public theorem pCoreOf_map_of_injective (hφ : Function.Injective φ) (K : Subgroup B) :
    pCoreOf 2 (K.map φ) = (pCoreOf 2 K).map φ := by
  unfold CFSG.Open.pCoreOf
  rw [← CFSG.LieType.BorelTits.map_pCore_mulEquiv 2 (K.equivMapOfInjective φ hφ),
    Subgroup.map_map, Subgroup.map_map]
  rfl

end CFSG.Quasithin.H13.NQCore

namespace CFSG.LocalAnalysis.EvenBN.G2
open Subgroup
open scoped commutatorElement Pointwise
variable {G : Type*} [Group G]

public theorem normalizer_le_normalizer_of_characteristic_subgroupOf {X H : Subgroup G} (hXH : X ≤ H)
    (hc : (X.subgroupOf H).Characteristic) :
    normalizer (H : Set G) ≤ normalizer (X : Set G) := by
  have := hc
  have h1 := Holt.General.NoRelevant.normalizer_le_normalizer_map (X.subgroupOf H)
  rwa [Subgroup.map_subgroupOf_eq_of_le hXH] at h1

end CFSG.LocalAnalysis.EvenBN.G2

namespace CFSG.AGLEmbeddingD2.GN
open CFSG.Open
open scoped commutatorElement
variable {X : Type} [Group X]

public theorem normal_pCoreOf_top : (pCoreOf 2 (⊤ : Subgroup X)).Normal :=
  Subgroup.normalizer_eq_top_iff.1
    (top_le_iff.1 (CFSG.LieType.BorelTits.le_normalizer_pCoreOf 2 ⊤))

end CFSG.AGLEmbeddingD2.GN

namespace CFSG.Quasithin.Fan86
open CFSG.Open
open CFSG.LieType.BorelTits

public theorem card_pCoreOf_eq_of_mulEquiv {G G' : Type*} [Group G] [Group G'] {H : Subgroup G}
    {K : Subgroup G'} (e : ↥H ≃* ↥K) : Nat.card (pCoreOf 2 H) = Nat.card (pCoreOf 2 K) := by
  have h1 : Nat.card (pCoreOf 2 H) = Nat.card (CFSG.Open.pCore 2 ↥H) :=
    Subgroup.card_map_of_injective H.subtype_injective
  have h2 : Nat.card (pCoreOf 2 K) = Nat.card (CFSG.Open.pCore 2 ↥K) :=
    Subgroup.card_map_of_injective K.subtype_injective
  rw [h1, h2, ← map_pCore_mulEquiv 2 e, Subgroup.card_map_of_injective e.injective]

end CFSG.Quasithin.Fan86

namespace CFSG.Quasithin.F6
open CFSG.Open
open CFSG.LieType.BorelTits
variable {G : Type} [Group G] [Finite G] {I : Subgroup G}

omit [Finite G] in
public theorem map_pCoreOf_subgroupOf {H : Subgroup G} (hHI : H ≤ I) :
    (pCoreOf 2 (H.subgroupOf I)).map I.subtype = pCoreOf 2 H := by
  let ψ : ↥(H.subgroupOf I) ≃* ↥H := Subgroup.subgroupOfEquivOfLe hHI
  unfold pCoreOf
  rw [Subgroup.map_map, ← map_pCore_mulEquiv 2 ψ, Subgroup.map_map]
  congr 1

end CFSG.Quasithin.F6

namespace CFSG.Quasithin.H13.A6.A6Id
open CFSG.Open
open CFSG.LieType.BorelTits

public theorem eq_one_of_pow_three {G : Type} [Group G] [Finite G] {X : Subgroup G} {c : G}
    (hc : c ∈ pCoreOf 2 X) (hc3 : c ^ 3 = 1) : c = 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨n, hn⟩ := pCoreOf_isPGroup 2 X ⟨c, hc⟩
  have h2 : c ^ 2 ^ n = 1 := by
    have := congrArg Subtype.val hn
    simpa using this
  have h1 : orderOf c ∣ 3 := orderOf_dvd_of_pow_eq_one hc3
  have h3 : orderOf c ∣ 2 ^ n := orderOf_dvd_of_pow_eq_one h2
  have hcop : Nat.Coprime 3 (2 ^ n) := Nat.Coprime.pow_right n (by norm_num)
  rw [← orderOf_eq_one_iff]
  exact Nat.dvd_one.mp (hcop ▸ Nat.dvd_gcd h1 h3)

end CFSG.Quasithin.H13.A6.A6Id

namespace CFSG.Quasithin.H13.K1262Two
open CFSG.Open
variable {G : Type} {S : Type} [Group G] [Group S]

public theorem pCoreOf_map_mulEquiv (ψ : G ≃* S) (Y : Subgroup G) :
    pCoreOf 2 (Y.map ψ.toMonoidHom) = (pCoreOf 2 Y).map ψ.toMonoidHom := by
  let χ : ↥Y ≃* ↥(Y.map ψ.toMonoidHom) :=
    Subgroup.equivMapOfInjective Y ψ.toMonoidHom ψ.injective
  unfold pCoreOf
  rw [← CFSG.LieType.BorelTits.map_pCore_mulEquiv 2 χ, Subgroup.map_map, Subgroup.map_map]
  congr 1

end CFSG.Quasithin.H13.K1262Two

namespace CFSG.Quasithin.B6
open CFSG.Open

public theorem pCoreOf_top (r : ℕ) (X : Type*) [Group X] :
    pCoreOf r (⊤ : Subgroup X) = CFSG.Open.pCore r X := by
  unfold pCoreOf
  have := CFSG.LieType.BorelTits.map_pCore_mulEquiv r (Subgroup.topEquiv : (⊤ : Subgroup X) ≃* X)
  exact this

end CFSG.Quasithin.B6

namespace CFSG.LocalAnalysis.EvenBN.TrialityD4.ProductCase.ProductDecompAux
open Subgroup
open CFSG.Open
open scoped MatrixGroups
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem pCoreOf_map_conj (H : Subgroup G) (g : G) :
    pCoreOf 2 (H.map (MulAut.conj g).toMonoidHom) =
      (pCoreOf 2 H).map (MulAut.conj g).toMonoidHom :=
  CFSG.LieType.BorelTits.pCoreOf_map_mulEquiv 2 (MulAut.conj g) H

end CFSG.LocalAnalysis.EvenBN.TrialityD4.ProductCase.ProductDecompAux

namespace CFSG.AGLEmbedding
open CFSG.Open
variable {G : Type} [Group G]

public theorem _root_.CFSG.StandardType.pCoreOf_map_conj (p : ℕ) (Y : Subgroup G) (g : G) :
    pCoreOf p (Y.map (MulAut.conj g).toMonoidHom) =
      (pCoreOf p Y).map (MulAut.conj g).toMonoidHom :=
  LieType.BorelTits.pCoreOf_map_mulEquiv p (MulAut.conj g) Y

end CFSG.AGLEmbedding

namespace CFSG.Quasithin.H13.L32A
open CFSG.Open
open CFSG.LieType.BorelTits
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem pCoreOf_centralizer_ne_bot {u : G} (hu1 : u ≠ 1) (hu2 : u * u = 1) :
    pCoreOf 2 (Subgroup.centralizer ({u} : Set G)) ≠ ⊥ := by
  have hle : Subgroup.zpowers u ≤ Subgroup.centralizer ({u} : Set G) :=
    (Subgroup.zpowers_le).mpr (Subgroup.mem_centralizer_singleton_iff.mpr rfl)
  have hN : Subgroup.centralizer ({u} : Set G) ≤
      Subgroup.normalizer (Subgroup.zpowers u : Set G) := by
    intro g hg
    rw [Subgroup.mem_normalizer_iff]
    intro x
    have hc : Commute g u := Subgroup.mem_centralizer_singleton_iff.mp hg
    have hn : ∀ n : ℤ, g * u ^ n * g⁻¹ = u ^ n := fun n => by
      rw [(hc.zpow_right n).eq, mul_inv_cancel_right]
    constructor
    · intro hx
      obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
      exact Subgroup.mem_zpowers_iff.mpr ⟨n, (hn n).symm⟩
    · intro hx
      obtain ⟨n, hxn⟩ := Subgroup.mem_zpowers_iff.mp hx
      refine Subgroup.mem_zpowers_iff.mpr ⟨n, ?_⟩
      have e : g * x * g⁻¹ = g * u ^ n * g⁻¹ := by rw [hn n]; exact hxn.symm
      simpa using e.symm
  have hp : IsPGroup 2 (Subgroup.zpowers u) := by
    have h2 : orderOf u = 2 := orderOf_eq_prime (by rw [pow_two]; exact hu2) hu1
    refine IsPGroup.of_card (n := 1) ?_
    rw [Nat.card_zpowers, h2, pow_one]
  have hle' := le_pCoreOf_of_le_normalizer 2 hle hN hp
  intro hb
  apply hu1
  have : u ∈ pCoreOf 2 (Subgroup.centralizer ({u} : Set G)) := hle' (Subgroup.mem_zpowers u)
  rwa [hb, Subgroup.mem_bot] at this

end CFSG.Quasithin.H13.L32A

namespace CFSG.LocalAnalysis.RankThreeTheoremC.SmallRankE3.FongLevi
open Subgroup
open CFSG.Open (pCoreOf)

public theorem pCoreOf_map_injective {G G' : Type*} [Group G] [Group G'] (r : ℕ) (f : G →* G')
    (hf : Function.Injective f) (H : Subgroup G) :
    pCoreOf r (H.map f) = (pCoreOf r H).map f := by
  unfold pCoreOf
  let φ : ↥H ≃* ↥(H.map f) := H.equivMapOfInjective f hf
  rw [← CFSG.LieType.BorelTits.map_pCore_mulEquiv r φ, Subgroup.map_map, Subgroup.map_map]
  congr 1

end CFSG.LocalAnalysis.RankThreeTheoremC.SmallRankE3.FongLevi

namespace CFSG.RankThree.PartTwo.Sec15.Proof155w
open CFSG
variable {G : Type} [Group G] [Finite G]

public theorem pCoreOf_le_pCoreOf_of_eq_sup {X Y : Subgroup G} (hXY : X ≤ Y)
    (hY : Y = X ⊔ CFSG.Open.pCoreOf 2 Y) :
    CFSG.Open.pCoreOf 2 X ≤ CFSG.Open.pCoreOf 2 Y := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set P := CFSG.Open.pCoreOf 2 X ⊔ CFSG.Open.pCoreOf 2 Y with hP
  have hXOY : CFSG.Open.pCoreOf 2 X ≤ Subgroup.normalizer (CFSG.Open.pCoreOf 2 Y : Set G) :=
    ((CFSG.LieType.BorelTits.pCoreOf_le 2 X).trans hXY).trans
      (CFSG.LieType.BorelTits.le_normalizer_pCoreOf 2 Y)
  have hP2 : IsPGroup 2 P :=
    (CFSG.LieType.BorelTits.pCoreOf_isPGroup (r := 2) X).to_sup_of_normal_right'
      (CFSG.LieType.BorelTits.pCoreOf_isPGroup (r := 2) Y) hXOY
  have hPY : P ≤ Y :=
    sup_le ((CFSG.LieType.BorelTits.pCoreOf_le 2 X).trans hXY)
      (CFSG.LieType.BorelTits.pCoreOf_le 2 Y)
  have hYP : Y ≤ Subgroup.normalizer (P : Set G) :=
    hY.le.trans (sup_le (Quasithin.H13.Ch4.CentK.le_normalizer_sup_centKU5 (CFSG.LieType.BorelTits.le_normalizer_pCoreOf 2 X)
      (hXY.trans (CFSG.LieType.BorelTits.le_normalizer_pCoreOf 2 Y)))
      ((le_sup_right : CFSG.Open.pCoreOf 2 Y ≤ P).trans Subgroup.le_normalizer))
  exact le_sup_left.trans (CFSG.LieType.BorelTits.le_pCoreOf_of_le_normalizer 2 hPY hYP hP2)

end CFSG.RankThree.PartTwo.Sec15.Proof155w

namespace CFSG.Quasithin.SBc17
open CFSG.Open
open CFSG.LieType.BorelTits
variable {G : Type} [Group G]

public theorem inf_pCoreOf_sup_le [Finite G] (J R : Subgroup G) :
    J ⊓ pCoreOf 2 (J ⊔ R) ≤ pCoreOf 2 J := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine CFSG.LieType.BorelTits.le_pCoreOf_of_le_normalizer 2 inf_le_left ?_
    ((CFSG.LieType.BorelTits.pCoreOf_isPGroup 2 (J ⊔ R)).to_le inf_le_right)
  intro x hx
  exact LocalAnalysis.WeakClosure81.seven_twelve_root_mem_normalizer_inf (Subgroup.le_normalizer hx)
    (CFSG.LieType.BorelTits.le_normalizer_pCoreOf 2 (J ⊔ R) (Subgroup.mem_sup_left hx))

end CFSG.Quasithin.SBc17
