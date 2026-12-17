module

public import CFSG.Yardstones.Md0ec50421ce4.Definitions
public import CFSG.Adapters.ProjectiveSpecialLinear
public import CFSG.LocalAnalysis.AGLEmbeddingD2.Ambient
public import CFSG.LocalAnalysis.GLTheoremB.GammaStarConj
import CFSG.Shared.Mathlib.GroupTheory.Index_3

public section

namespace CFSG.LocalAnalysis.GLTheoremA

open CFSG.Open CFSG.Yardstones.Md0ec50421ce4 CFSG.LocalAnalysis.GLTheoremB
open scoped commutatorElement

section ElemAbelian

variable {G : Type} [Group G]

end ElemAbelian

section TwoLocalRank

variable {G : Type} [Group G] [Finite G]

theorem bddAbove_twoLocalPRanks {p : ℕ} (hp : 1 < p) :
    BddAbove {k | ∃ H : Subgroup G, IsTwoLocal H ∧ CFSG.Open.pRank p H = k} := by
  refine ⟨Nat.card G, ?_⟩
  rintro k ⟨H, -, rfl⟩
  obtain ⟨E, -, -, hE⟩ := CFSG.SectionRank.exists_pRank hp H
  have h1 : CFSG.Open.pRank p H < p ^ CFSG.Open.pRank p H := Nat.lt_pow_self hp
  have h2 : p ^ CFSG.Open.pRank p H ≤ Nat.card G := hE ▸ Subgroup.card_le_card_group E
  change CFSG.Open.pRank p H ≤ Nat.card G
  omega

theorem pRank_normalizer_le {p : ℕ} (hp : 1 < p) {S : Subgroup G} (hS : S ≠ ⊥)
    (hS2 : IsPGroup 2 S) :
    CFSG.Open.pRank p (Subgroup.normalizer (S : Set G)) ≤ GLATwoLocalRank p G :=
  le_csSup (bddAbove_twoLocalPRanks hp) ⟨_, ⟨S, hS, hS2, rfl⟩, rfl⟩

theorem card_le_pow_glaTwoLocalRank {p : ℕ} (hp : p.Prime) {E S : Subgroup G}
    (hE : IsElemAbelian p E) (hS : S ≠ ⊥) (hS2 : IsPGroup 2 S)
    (hES : E ≤ Subgroup.normalizer (S : Set G)) :
    Nat.card E ≤ p ^ GLATwoLocalRank p G := by
  obtain ⟨k, hk⟩ := RankThreeUC.S15.two_le_pRank_centralizer_aux_card_pow hp hE
  have h1 : k ≤ CFSG.Open.pRank p (Subgroup.normalizer (S : Set G)) :=
    CFSG.SectionRank.le_pRank hp.one_lt hES hE hk
  rw [hk]
  exact Nat.pow_le_pow_right hp.pos (h1.trans (pRank_normalizer_le hp.one_lt hS hS2))

theorem GLAIsBmax.eq_of_le {p : ℕ} (hp : p.Prime) {B E S : Subgroup G} (hB : GLAIsBmax p B)
    (hBE : B ≤ E) (hE : IsElemAbelian p E) (hS : S ≠ ⊥) (hS2 : IsPGroup 2 S)
    (hES : E ≤ Subgroup.normalizer (S : Set G)) : E = B := by
  have h1 := card_le_pow_glaTwoLocalRank hp hE hS hS2 hES
  rw [← hB.2.1] at h1
  exact (Subgroup.eq_of_le_of_card_ge hBE h1).symm

theorem GLAIsBmax.isPGroup {p : ℕ} {B : Subgroup G} (hB : GLAIsBmax p B) : IsPGroup p B :=
  RankThreeTheoremC.isPGroup_of_openIsElemAbelian hB.1

end TwoLocalRank

section CentMod

variable {G : Type} [Group G]

theorem normalizer_le_normalizer_glaPPrimeCoreOf (p : ℕ) (L : Subgroup G) :
    Subgroup.normalizer (L : Set G) ≤
      Subgroup.normalizer (GLAPPrimeCoreOf p L : Set G) := by
  intro g hg
  rw [mem_normalizer_iff_gLBConj_eq] at hg ⊢
  rw [← glaPPrimeCoreOf_gLBConj, hg]

theorem commutatorElement_mul_right (l a b : G) :
    ⁅l, a * b⁆ = ⁅l, a⁆ * (a * ⁅l, b⁆ * a⁻¹) := by
  simp only [commutatorElement_def, mul_inv_rev, mul_assoc, inv_mul_cancel_left]

@[expose] def centModSubgroup (p : ℕ) (L : Subgroup G) : Subgroup G where
  carrier := {g | g ∈ Subgroup.normalizer (L : Set G) ∧ ∀ l ∈ L, ⁅l, g⁆ ∈ GLAPPrimeCoreOf p L}
  one_mem' := ⟨Subgroup.one_mem _, fun l _ => by
    rw [commutatorElement_one_right]
    exact Subgroup.one_mem _⟩
  mul_mem' := by
    rintro a b ⟨ha, hLa⟩ ⟨hb, hLb⟩
    refine ⟨Subgroup.mul_mem _ ha hb, fun l hl => ?_⟩
    rw [commutatorElement_mul_right]
    refine Subgroup.mul_mem _ (hLa l hl) ?_
    exact (Subgroup.mem_normalizer_iff.1
      (normalizer_le_normalizer_glaPPrimeCoreOf p L ha) _).1 (hLb l hl)
  inv_mem' := by
    rintro a ⟨ha, hLa⟩
    refine ⟨Subgroup.inv_mem _ ha, fun l hl => ?_⟩
    rw [comm_inv_right_eq]
    have hinv := Subgroup.inv_mem _ ha
    have := (Subgroup.mem_normalizer_iff.1
      (normalizer_le_normalizer_glaPPrimeCoreOf p L hinv) ⁅l, a⁆⁻¹).1
      (Subgroup.inv_mem _ (hLa l hl))
    simpa [inv_inv] using this

theorem mem_centModSubgroup {p : ℕ} {L : Subgroup G} {g : G} :
    g ∈ centModSubgroup p L ↔
      g ∈ Subgroup.normalizer (L : Set G) ∧ ∀ l ∈ L, ⁅l, g⁆ ∈ GLAPPrimeCoreOf p L :=
  Iff.rfl

theorem centMod_iff {p : ℕ} {L : Subgroup G} {g : G} :
    CentMod p L g ↔ g ∈ centModSubgroup p L := by
  constructor
  · rintro ⟨hg, hL⟩
    exact ⟨hg, fun l hl => hL (Subgroup.commutator_mem_commutator hl
      (Subgroup.mem_zpowers g))⟩
  · intro hg
    refine ⟨hg.1, ?_⟩
    rw [Subgroup.commutator_le]
    intro l hl c hc
    have hc' : c ∈ centModSubgroup p L :=
      (Subgroup.zpowers_le.2 hg) hc
    exact hc'.2 l hl

theorem centMod_mul {p : ℕ} {L : Subgroup G} {a b : G} (ha : CentMod p L a)
    (hb : CentMod p L b) : CentMod p L (a * b) := by
  rw [centMod_iff] at *
  exact Subgroup.mul_mem _ ha hb

theorem centMod_inv {p : ℕ} {L : Subgroup G} {a : G} (ha : CentMod p L a) :
    CentMod p L a⁻¹ := by
  rw [centMod_iff] at *
  exact Subgroup.inv_mem _ ha

theorem centMod_one (p : ℕ) (L : Subgroup G) : CentMod p L 1 := by
  rw [centMod_iff]
  exact Subgroup.one_mem _

end CentMod

section Product

variable {X : Type*} [Group X]

theorem not_dvd_card_sup_of_le_normalizer [Finite X] {p : ℕ} (hp : p.Prime) {A B : Subgroup X}
    (hB : B ≤ Subgroup.normalizer (A : Set X)) (hA : ¬ p ∣ Nat.card A) (hBp : ¬ p ∣ Nat.card B) :
    ¬ p ∣ Nat.card (A ⊔ B : Subgroup X) := by
  intro h
  have h1 := GH74.GLS.Stage1.Thm3.Sec4.M.card_sup_mul_card_inf hB
  have h2 : p ∣ Nat.card A * Nat.card B := h1 ▸ dvd_mul_of_dvd_left h _
  rcases (Nat.Prime.dvd_mul hp).1 h2 with h3 | h3
  · exact hA h3
  · exact hBp h3

end Product

section MaxTwoLocal

variable {G : Type} [Group G] [Finite G]

theorem exists_maxTwoLocal_ge {H : Subgroup G} (hH : IsTwoLocal H) :
    ∃ M : Subgroup G, GLAIsMaxTwoLocal M ∧ H ≤ M := by
  classical
  set S : Set (Subgroup G) := {M | IsTwoLocal M ∧ H ≤ M} with hS
  obtain ⟨M, ⟨hM, hHM⟩, hmax⟩ := Set.exists_max_image S (fun M => Nat.card M) (Set.toFinite S)
    ⟨H, hH, le_rfl⟩
  refine ⟨M, ⟨hM, fun K hK hMK => ?_⟩, hHM⟩
  have hKS : K ∈ S := ⟨hK, hHM.trans hMK⟩
  exact (Subgroup.eq_of_le_of_card_ge hMK (hmax K hKS)).symm

theorem GLAIsBmax.exists_maxTwoLocal {p : ℕ} {B : Subgroup G} (hB : GLAIsBmax p B) :
    ∃ N : Subgroup G, GLAIsMaxTwoLocal N ∧ B ≤ N := by
  obtain ⟨U, hU, hU2, hBU⟩ := hB.2.2
  obtain ⟨N, hN, hUN⟩ := exists_maxTwoLocal_ge ⟨U, hU, hU2, rfl⟩
  exact ⟨N, hN, hBU.trans hUN⟩

end MaxTwoLocal

end CFSG.LocalAnalysis.GLTheoremA

end

namespace CFSG.LocalAnalysis.GLTheoremA.S9.Cl
open CFSG.Open
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

public theorem twoLocalRank_le_pRank_cl {p : ℕ} (hp : p.Prime) {B X : Subgroup G} (hB : GLAIsBmax p B)
    (_hBX : B ≤ X) : GLATwoLocalRank p ↥X ≤ CFSG.Open.pRank p B := by
  refine le_trans ?_ (CFSG.SectionRank.le_pRank hp.one_lt le_rfl hB.1 hB.2.1)
  unfold GLATwoLocalRank CFSG.Open.twoLocalPrimeRank
  refine csSup_le' ?_
  rintro k ⟨H, ⟨P, hP1, hP2, rfl⟩, rfl⟩
  have hPG1 : P.map X.subtype ≠ ⊥ := fun h =>
    hP1 ((Subgroup.map_eq_bot_iff_of_injective P X.subtype_injective).1 h)
  have hPG2 : IsPGroup 2 (P.map X.subtype) := hP2.map X.subtype
  have hle : (Subgroup.normalizer (P : Set ↥X)).map X.subtype ≤
      Subgroup.normalizer ((P.map X.subtype : Subgroup G) : Set G) :=
    Subgroup.le_normalizer_map _
  exact (CFSG.SectionRank.pRank_le_map hp.one_lt X.subtype X.subtype_injective _).trans
    ((CFSG.SectionRank.pRank_mono hp.one_lt hle).trans (pRank_normalizer_le hp.one_lt hPG1 hPG2))

end CFSG.LocalAnalysis.GLTheoremA.S9.Cl

namespace CFSG.LocalAnalysis.GLTheoremA.LevelLieU
open CFSG.Open
open CFSG.Yardstones.Md0ec50421ce4
open CFSG.LocalAnalysis.GLTheoremB
open scoped commutatorElement

public theorem pSimple_map_equiv {G G' : Type} [Group G] [Group G'] (p : ℕ) (e : G ≃* G')
    (K : Subgroup G) : Nonempty (PSimple p (K.map e.toMonoidHom) ≃* PSimple p K) := by
  let eK : ↥K ≃* ↥(K.map e.toMonoidHom) := K.equivMapOfInjective e.toMonoidHom e.injective
  have hO : (GLAPPrimeCore p ↥K).map eK.toMonoidHom = GLAPPrimeCore p ↥(K.map e.toMonoidHom) :=
    glaPPrimeCore_map_iso p eK
  let pq : PQuot p (K.map e.toMonoidHom) ≃* PQuot p K :=
    (QuotientGroup.congr (GLAPPrimeCore p ↥K) (GLAPPrimeCore p ↥(K.map e.toMonoidHom)) eK hO).symm
  exact ⟨QuotientGroup.congr _ _ pq (Subgroup.map_center_eq pq)⟩

end CFSG.LocalAnalysis.GLTheoremA.LevelLieU

namespace CFSG.LocalAnalysis.GLTheoremA.F151
open CFSG.Open
open CFSG.Yardstones.Md0ec50421ce4
open CFSG.LocalAnalysis.GLTheoremB

public theorem glaPComponent_map_mulEquiv' {p : ℕ} {A B : Type} [Group A] [Group B]
    (e : A ≃* B) {X K : Subgroup A} (h : GLAPComponent p X K) :
    GLAPComponent p (X.map e.toMonoidHom) (K.map e.toMonoidHom) := by
  obtain ⟨hKX, hsn, hcomp, hmin⟩ := h
  have hcomp₁ : e.toMonoidHom.comp e.symm.toMonoidHom = MonoidHom.id B := by
    ext x; simp
  have hcomp₂ : e.symm.toMonoidHom.comp e.toMonoidHom = MonoidHom.id A := by
    ext x; simp
  let eX : ↥X ≃* ↥(X.map e.toMonoidHom) :=
    Subgroup.equivMapOfInjective X e.toMonoidHom e.injective
  have hcore : (GLAPPrimeCore p ↥X).map (↑eX) =
      GLAPPrimeCore p ↥(X.map e.toMonoidHom) := by
    exact glaPPrimeCore_map_iso p eX
  let ζ : PQuot p X ≃* PQuot p (X.map e.toMonoidHom) :=
    QuotientGroup.congr (GLAPPrimeCore p ↥X) (GLAPPrimeCore p ↥(X.map e.toMonoidHom)) eX hcore
  have heX : ∀ x : ↥X, ((eX x : ↥(X.map e.toMonoidHom)) : B) = e (x : A) :=
    fun x => Subgroup.coe_equivMapOfInjective_apply X e.toMonoidHom e.injective x
  have heXsymm : ∀ y : ↥(X.map e.toMonoidHom),
      ((eX.symm y : ↥X) : A) = e.symm (y : B) := by
    intro y
    have h := heX (eX.symm y)
    rw [MulEquiv.apply_symm_apply] at h
    rw [h, MulEquiv.symm_apply_apply]
  have hbar : ∀ S : Subgroup A,
      (barX p X S).map ζ.toMonoidHom =
        barX p (X.map e.toMonoidHom) (S.map e.toMonoidHom) := by
    intro S
    ext z
    simp only [barX, Subgroup.mem_map]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨eX x, ?_, ?_⟩
      · rw [Subgroup.mem_subgroupOf] at hx ⊢
        exact Subgroup.mem_map_of_mem e.toMonoidHom hx
      · exact (QuotientGroup.congr_mk _ _ eX hcore x).symm
    · rintro ⟨y, hy, rfl⟩
      refine ⟨QuotientGroup.mk' _ (eX.symm y), ⟨eX.symm y, ?_, rfl⟩, ?_⟩
      · rw [Subgroup.mem_subgroupOf] at hy ⊢
        obtain ⟨s, hs, hse⟩ := hy
        have hsymm : e.symm (y : ↥(X.map e.toMonoidHom)) = s := by
          rw [← hse]
          exact MulEquiv.symm_apply_apply e s
        rw [heXsymm y, hsymm]
        exact hs
      · exact (QuotientGroup.congr_mk _ _ eX hcore (eX.symm y)).trans (by
          rw [MulEquiv.apply_symm_apply]; rfl)
  refine ⟨Subgroup.map_mono hKX, hsn.map e.toMonoidHom, ?_, ?_⟩
  · have hthis := CFSG.SignalizerFunctorTheorem.TransportA.isComponentOf_map ζ hcomp
    have htop : (⊤ : Subgroup (PQuot p X)).map
        (ζ : PQuot p X →* PQuot p (X.map e.toMonoidHom)) = ⊤ :=
      Subgroup.map_top_of_surjective ζ.toMonoidHom ζ.surjective
    rw [htop] at hthis
    convert hthis using 2
    exact (hbar K).symm
  · intro J' hJ' hJ'sn heq
    set J : Subgroup A := J'.map e.symm.toMonoidHom with hJdef
    have hJle : J ≤ K := by
      have hle' : J ≤ (K.map e.toMonoidHom).map e.symm.toMonoidHom :=
        Subgroup.map_mono (f := e.symm.toMonoidHom) hJ'.le
      rwa [Subgroup.map_map, hcomp₂, Subgroup.map_id] at hle'
    have hJlt : J < K := by
      refine lt_of_le_of_ne hJle ?_
      intro hJK
      apply hJ'.ne
      have hEq : (J'.map e.symm.toMonoidHom).map e.toMonoidHom = K.map e.toMonoidHom := by
        rw [← hJdef, hJK]
      rwa [Subgroup.map_map, hcomp₁, Subgroup.map_id] at hEq
    have hJsn : IsSubnormal J X := by
      have hle' : IsSubnormal (J'.map e.symm.toMonoidHom)
          ((X.map e.toMonoidHom).map e.symm.toMonoidHom) := hJ'sn.map e.symm.toMonoidHom
      rwa [Subgroup.map_map, hcomp₂, Subgroup.map_id] at hle'
    refine hmin J hJlt hJsn ?_
    have hJmap : J.map e.toMonoidHom = J' := by
      rw [hJdef, Subgroup.map_map, hcomp₁, Subgroup.map_id]
    exact Subgroup.map_injective ζ.injective (by
      change (barX p X J).map ζ.toMonoidHom = (barX p X K).map ζ.toMonoidHom
      rw [hbar J, hbar K, hJmap]
      exact heq)

end CFSG.LocalAnalysis.GLTheoremA.F151

namespace CFSG.LocalAnalysis.GLTheoremA.P55
open CFSG.Open
open scoped commutatorElement Pointwise
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem conj_mem_centModSubgroup {p : ℕ} {J : Subgroup G} {g c : G}
    (hg : g ∈ Subgroup.normalizer (J : Set G)) (hc : c ∈ centModSubgroup p J) :
    g * c * g⁻¹ ∈ centModSubgroup p J := by
  obtain ⟨hcN, hcJ⟩ := hc
  refine ⟨?_, fun l hl => ?_⟩
  · exact Subgroup.mul_mem _ (Subgroup.mul_mem _ hg hcN) (Subgroup.inv_mem _ hg)
  · have hl' : g⁻¹ * l * g ∈ J := by
      have := (Subgroup.mem_normalizer_iff.1 (Subgroup.inv_mem _ hg) l).1 hl
      simpa using this
    have h1 := hcJ _ hl'
    have h2 : g * ⁅g⁻¹ * l * g, c⁆ * g⁻¹ ∈ GLAPPrimeCoreOf p J :=
      (Subgroup.mem_normalizer_iff.1 (normalizer_le_normalizer_glaPPrimeCoreOf p J hg) _).1 h1
    have h3 : ⁅l, g * c * g⁻¹⁆ = g * ⁅g⁻¹ * l * g, c⁆ * g⁻¹ := by
      simp only [commutatorElement_def]; group
    rw [h3]; exact h2

end CFSG.LocalAnalysis.GLTheoremA.P55

namespace CFSG.LocalAnalysis.GLTheoremA
open CFSG.Open
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem normalizer_le_normalizer_centModSubgroup (p : ℕ) (L : Subgroup G) :
    Subgroup.normalizer (L : Set G) ≤ Subgroup.normalizer (centModSubgroup p L : Set G) := by
  have key : ∀ n ∈ Subgroup.normalizer (L : Set G), ∀ g ∈ centModSubgroup p L,
      n * g * n⁻¹ ∈ centModSubgroup p L := by
    intro n hn g hg
    refine ⟨Subgroup.mul_mem _ (Subgroup.mul_mem _ hn hg.1) (Subgroup.inv_mem _ hn),
      fun l hl => ?_⟩
    have hl' : n⁻¹ * l * n⁻¹⁻¹ ∈ L := (Subgroup.mem_normalizer_iff.1 (Subgroup.inv_mem _ hn) l).1 hl
    have h1 := hg.2 _ hl'
    have h2 := (Subgroup.mem_normalizer_iff.1
      (normalizer_le_normalizer_glaPPrimeCoreOf p L hn) _).1 h1
    have h3 : n * ⁅n⁻¹ * l * n⁻¹⁻¹, g⁆ * n⁻¹ = ⁅l, n * g * n⁻¹⁆ := by
      simp [commutatorElement_def, mul_assoc]
    rwa [h3] at h2
  intro n hn
  rw [Subgroup.mem_normalizer_iff]
  intro g
  refine ⟨key n hn g, fun h => ?_⟩
  have := key n⁻¹ (Subgroup.inv_mem _ hn) _ h
  simpa [mul_assoc] using this

end CFSG.LocalAnalysis.GLTheoremA

namespace CFSG.LocalAnalysis.GLTheoremA
open CFSG.Open
variable {G : Type} [Group G] [Finite G]

public theorem exists_glaIsBmax {p : ℕ} (hp : 1 < p) (h : 0 < GLATwoLocalRank p G) :
    ∃ B : Subgroup G, GLAIsBmax p B := by
  classical
  set S : Set ℕ := {k | ∃ H : Subgroup G, IsTwoLocal H ∧ CFSG.Open.pRank p H = k}
  have hS : GLATwoLocalRank p G = sSup S := rfl
  have hne : S.Nonempty := by
    by_contra hS'
    rw [Set.not_nonempty_iff_eq_empty] at hS'
    rw [hS, hS'] at h
    simp at h
  obtain ⟨H, hH, hHk⟩ := Nat.sSup_mem hne (bddAbove_twoLocalPRanks hp)
  obtain ⟨E, hEH, hE, hEc⟩ := CFSG.SectionRank.exists_pRank hp H
  obtain ⟨P, hP, hP2, rfl⟩ := hH
  refine ⟨E, hE, ?_, P, hP, hP2, hEH⟩
  rw [hEc, hHk, ← hS]

end CFSG.LocalAnalysis.GLTheoremA

namespace CFSG.LocalAnalysis.GLTheoremA.P55
open CFSG.Open
open CFSG.Yardstones.Md0ec50421ce4
open scoped commutatorElement Pointwise
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem exists_centMod_mul_of_inducesInnerMod {p : ℕ} {J : Subgroup G} {g : G}
    (hg : g ∈ Subgroup.normalizer (J : Set G)) (h : InducesInnerMod p J g) :
    ∃ c ∈ centModSubgroup p J, ∃ l ∈ J, g = c * l := by
  obtain ⟨l, hl, hy⟩ := h
  refine ⟨g * l⁻¹, ⟨?_, fun x hx => ?_⟩, l, hl, by group⟩
  · exact Subgroup.mul_mem _ hg (Subgroup.inv_mem _ (Subgroup.le_normalizer hl))
  · have h1 := hy x⁻¹ (J.inv_mem hx)
    have h2 : g * ((l⁻¹ * x⁻¹ * l)⁻¹ * (g⁻¹ * x⁻¹ * g)) * g⁻¹ ∈ GLAPPrimeCoreOf p J :=
      (Subgroup.mem_normalizer_iff.1 (normalizer_le_normalizer_glaPPrimeCoreOf p J hg) _).1 h1
    have h3 : ⁅x, g * l⁻¹⁆ = (g * ((l⁻¹ * x⁻¹ * l)⁻¹ * (g⁻¹ * x⁻¹ * g)) * g⁻¹)⁻¹ := by
      simp only [commutatorElement_def]; group
    rw [h3]; exact Subgroup.inv_mem _ h2

end CFSG.LocalAnalysis.GLTheoremA.P55

namespace CFSG.LocalAnalysis.GLTheoremA.I142
open CFSG.Open
open scoped commutatorElement

end CFSG.LocalAnalysis.GLTheoremA.I142
