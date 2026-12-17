module

public import CFSG.LocalAnalysis.GLTheoremA.PartI.I112CtxExt
public import CFSG.LocalAnalysis.GLTheoremA.PartI.ExcBridge
public import CFSG.LocalAnalysis.GLTheoremA.PartI.I1122
public import CFSG.LocalAnalysis.GLTheoremA.S8.Lemma84Inputs
public import CFSG.LocalAnalysis.GLTheoremA.S8.Lemma89
public import CFSG.HardMathSupport.Timmesfeld.Coordinator.ScopeBInputs
public import CFSG.HardMathSupport.Solomon.Coordinator.T112TCAll
public import CFSG.HardMathSupport.Solomon.Coordinator.T112MHolds
public import CFSG.HardMathSupport.Solomon.UniquenessMaximal.Sec6FNotL2
public import CFSG.HardMathSupport.Solomon.LocalBalance.Lemma26
public import CFSG.HardMathSupport.Solomon.LocalBalance.Lemma53
public import CFSG.HardMathSupport.Solomon.Coordinator.LieOrderBridgeHolds
import CFSG.Mathlib.GroupTheory.SpecificGroups.Alternating
import CFSG.Shared.HardMathSupport.Solomon.Coordinator.Defs
import CFSG.Shared.LocalAnalysis.GLTheoremA.PartI.ExcBridge
import CFSG.Shared.Mathlib.GroupTheory.SpecificGroups.Alternating_2
import CFSG.Shared.Sporadic.Bridge.BBound

public section


variable {G : Type} [Group G] [Finite G]

namespace CFSG.LocalAnalysis.GLTheoremA

open CFSG.Open CFSG.Yardstones.Md0ec50421ce4 CFSG.LocalAnalysis.GLTheoremB
open CFSG.HardMathSupport.Solomon.LocalBalance CFSG.HardMathSupport.Timmesfeld.ComponentBalance
open CFSG.HardMathSupport.Solomon.Coordinator CFSG.HardMathSupport.Solomon.UniquenessMaximal
open CFSG.HardMathSupport.Timmesfeld.Tables.Census

variable {G : Type} [Group G] [Finite G]

private theorem i112b_card_le_nine
    {L : Subgroup G}
    (hcase : IsLTwoOddPow (barOf 3 L) ∨
      (∀ R : Subgroup G, R ≤ L → IsPGroup 3 ↥R →
        (∀ S : Subgroup G, S ≤ L → IsPGroup 3 ↥S → R ≤ S → S = R) → IsThreeOnePlusTwo R))
    {W : Subgroup G} (hWL : W ≤ L) (hW : IsElemAbelian 3 W) : Nat.card W ≤ 3 ^ 2 := by
  rcases hcase with h | h
  · exact (i113_card_le_three_of_isL2 h hWL hW).trans (by norm_num)
  · exact i113_card_le_nine_of_max h hWL hW

end CFSG.LocalAnalysis.GLTheoremA

namespace CFSG.LocalAnalysis.GLTheoremA.S8.L89

open CFSG.Open CFSG.Yardstones.Md0ec50421ce4 CFSG.LocalAnalysis.GLTheoremB
open CFSG.HardMathSupport.Solomon.LocalBalance CFSG.HardMathSupport.Timmesfeld.ComponentBalance
open CFSG.HardMathSupport.Solomon.Coordinator
open CFSG.HardMathSupport.Timmesfeld.Coordinator CFSG.HardMathSupport.Timmesfeld.Tables.Census
open CFSG.LocalAnalysis.GLTheoremA CFSG.HardMathSupport.Solomon.UniquenessMaximal

variable {G : Type} [Group G] [Finite G]

theorem i112NormAt_holds
    (hsimple : IsSimpleGroup G) (hKP : CFSG.Open.IsKProper G) (p : ℕ) :
    I112NormAt G p := by
  unfold I112NormAt
  intro hp hp2 X B L hXK hB hBX hL hE
  obtain ⟨E, hEL, hE', hE3⟩ := hE
  by_contra hnL
  have hr : GLATwoLocalRank p ↥X ≤ CFSG.Open.pRank p B := glaTwoLocalRank_le_pRank_of_isBmax hp hB X
  obtain ⟨-, h3, -, -, hcase⟩ := i112c_ext tables112_holds tableL2_unconditional tables112Types_holds
    tables112More_holds hsimple hKP hp hp2 hB.1 hBX hr hL hnL
  subst h3
  have hcase' : IsLTwoOddPow (barOf 3 L) ∨
      (∀ R : Subgroup G, R ≤ L → IsPGroup 3 ↥R →
        (∀ S : Subgroup G, S ≤ L → IsPGroup 3 ↥S → R ≤ S → S = R) → IsThreeOnePlusTwo R) := by
    rcases hcase with h | ⟨-, -, hR⟩
    · exact Or.inl h
    · exact Or.inr fun R h1 h2 h3 => (hR R h1 h2 h3).1
  have hle := i112b_card_le_nine hcase' hEL hE'
  have h33 : (3 : ℕ) ^ 3 ≤ 3 ^ 2 := hE3.trans hle
  norm_num at h33

end CFSG.LocalAnalysis.GLTheoremA.S8.L89

namespace CFSG.LocalAnalysis.GLTheoremA

open CFSG.Open CFSG.Yardstones.Md0ec50421ce4 CFSG.LocalAnalysis.GLTheoremB
open CFSG.HardMathSupport.Solomon.LocalBalance CFSG.HardMathSupport.Timmesfeld.ComponentBalance
open CFSG.HardMathSupport.Solomon.Coordinator CFSG.HardMathSupport.Solomon.UniquenessMaximal
open CFSG.HardMathSupport.Timmesfeld.Tables.Census

private theorem i112b_card_J3
    {S : Type} [Group S]
    (φ : S ≃* (TauCeti.CFSGIndex.sporadic TauCeti.SporadicName.J3).Group) :
    Nat.card S = 50232960 := by
  obtain ⟨e⟩ := RankThree.PartOne.TCB.nonempty_carrier_mulEquiv_group TauCeti.SporadicName.J3
  calc Nat.card S = Nat.card (TauCeti.CFSGIndex.sporadic TauCeti.SporadicName.J3).Group :=
        Nat.card_congr φ.toEquiv
    _ = Nat.card (Blueprint.NativeSporadic.Carrier TauCeti.SporadicName.J3) :=
        Nat.card_congr e.symm.toEquiv
    _ = 50232960 := CFSG.Sporadic.J3.card_J3

private theorem i112b_card_M22
    {S : Type} [Group S]
    (φ : S ≃* (TauCeti.CFSGIndex.sporadic TauCeti.SporadicName.M22).Group) :
    Nat.card S = 443520 := by
  obtain ⟨e⟩ := RankThree.PartOne.TCB.nonempty_carrier_mulEquiv_group TauCeti.SporadicName.M22
  calc Nat.card S = Nat.card (TauCeti.CFSGIndex.sporadic TauCeti.SporadicName.M22).Group :=
        Nat.card_congr φ.toEquiv
    _ = Nat.card (Blueprint.NativeSporadic.Carrier TauCeti.SporadicName.M22) :=
        Nat.card_congr e.symm.toEquiv
    _ = 443520 := CFSG.Sporadic.Mathieu.card_M22

private theorem i112b_lie_twistedA
    {S : Type} [Group S] [Finite S] (n : ℕ) (q : TauCeti.PrimePower)
    (hv : (TauCeti.LieTypeIndex.twistedA n q).Valid)
    (φ : S ≃* (TauCeti.CFSGIndex.lie ⟨TauCeti.LieTypeIndex.twistedA n q, hv⟩).Group) :
    Nat.card S = CFSG.Open.orderTwistedA n q.card :=
  lieOrderBridge_holds ⟨TauCeti.LieTypeIndex.twistedA n q, hv⟩ S ⟨φ⟩

private theorem i112b_orderA2_ne
    {Q : ℕ} (hQ : Q % 9 = 4 ∨ Q % 9 = 7) (N : ℕ)
    (hN : N = 181440 ∨ N = 50232960 ∨ N = 1451520 ∨ N = 193709880 ∨ N = 1056706560) :
    CFSG.Open.orderA 2 Q ≠ N := by
  by_cases hQ19 : 19 ≤ Q
  · intro h
    have hb := i112b_bound_A hQ19
    rw [i112b_orderA2 (by omega)] at h
    have hN' : 1100000000 ≤ N := h ▸ hb
    rcases hN with rfl | rfl | rfl | rfl | rfl <;> norm_num at hN'
  · push Not at hQ19
    interval_cases Q <;> first | omega | (rcases hN with rfl | rfl | rfl | rfl | rfl <;> decide)

private theorem i112b_orderTwistedA2_ne
    {Q : ℕ} (hQ : Q % 9 = 2 ∨ Q % 9 = 5) (hQ3 : 3 ≤ Q) (N : ℕ)
    (hN : N = 181440 ∨ N = 50232960 ∨ N = 1451520 ∨ N = 193709880 ∨ N = 1056706560) :
    CFSG.Open.orderTwistedA 2 Q ≠ N := by
  by_cases hQ19 : 19 ≤ Q
  · intro h
    have hb := bound_T hQ19
    rw [i112b_orderTwistedA2 (by omega)] at h
    have hN' : 1100000000 ≤ N := h ▸ hb
    rcases hN with rfl | rfl | rfl | rfl | rfl <;> norm_num at hN'
  · push Not at hQ19
    interval_cases Q <;> first | omega | (rcases hN with rfl | rfl | rfl | rfl | rfl <;> decide)

private theorem i112b_L2_ne
    (n : ℕ) (hn : n % 2 = 1) (hn1 : 1 < n) (N : ℕ)
    (hN : N = 181440 ∨ N = 50232960 ∨ N = 1451520 ∨ N = 193709880 ∨ N = 1056706560) :
    2 ^ n * (4 ^ n - 1) ≠ N := by
  intro h
  have hn30 : n ≤ 30 := by
    by_contra hc
    push Not at hc
    have h2 : 2 ^ 31 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h4 : 16 ≤ 4 ^ n := by
      calc 16 = 4 ^ 2 := by norm_num
        _ ≤ 4 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 3 ≤ 4 ^ n - 1 := by omega
    have hbig : 2 ^ 31 * 3 ≤ 2 ^ n * (4 ^ n - 1) := Nat.mul_le_mul h2 h3
    rw [h] at hbig
    rcases hN with rfl | rfl | rfl | rfl | rfl <;> norm_num at hbig
  interval_cases n <;> first | omega

private theorem i112b_card_of_excIndex
    {S : Type} [Group S] [Finite S] (i : TauCeti.CFSGIndex)
    (φ : S ≃* i.Group) (h : excIndex i) :
    Nat.card S = 360 ∨ Nat.card S = 2520 ∨ Nat.card S = 443520 ∨
      (∃ Q : ℕ, (Q % 9 = 4 ∨ Q % 9 = 7) ∧ Nat.card S = CFSG.Open.orderA 2 Q) ∨
      (∃ Q : ℕ, (Q % 9 = 2 ∨ Q % 9 = 5) ∧ 3 ≤ Q ∧ Nat.card S = CFSG.Open.orderTwistedA 2 Q) := by
  cases i with
  | cyclic p hp => exact h.elim
  | alternating n hn =>
    rcases h with h | h
    · have hn6 : n = 6 := h
      subst hn6
      left
      rw [Nat.card_congr φ.toEquiv, ComponentClassification.CatalogueSchreierAlternating.DegreeSix.card_alternating_six]
    · have hn7 : n = 7 := h
      subst hn7
      right; left
      rw [Nat.card_congr φ.toEquiv, card_alt7]
  | sporadic s =>
    have hs : s = TauCeti.SporadicName.M22 := h
    subst hs
    right; right; left
    exact i112b_card_M22 φ
  | lie j =>
    rcases j with ⟨d, hv⟩
    cases d with
    | A n q =>
      rcases n with _ | _ | _ | n
      · exact h.elim
      · exact h.elim
      · have hq : q.card % 9 = 4 ∨ q.card % 9 = 7 := h
        right; right; right; left
        exact ⟨q.card, hq, H1431c.altS_card_lieA 2 q hv φ⟩
      · exact h.elim
    | twistedA n q =>
      rcases n with _ | _ | _ | n
      · exact h.elim
      · exact h.elim
      · have hq : q.card % 9 = 2 ∨ q.card % 9 = 5 := h
        have hq3 : 3 ≤ q.card :=
          ((TauCeti.LieTypeIndex.inStandardRange_iff _).1
            ((TauCeti.LieTypeIndex.valid_iff _).1 hv).1).2 rfl
        right; right; right; right
        exact ⟨q.card, hq, hq3, i112b_lie_twistedA 2 q hv φ⟩
      · exact h.elim
    | _ => exact h.elim

private theorem i112b_card_of_isType1430
    {S : Type} [Group S] [Finite S] (i : TauCeti.CFSGIndex)
    (φ : S ≃* i.Group) (h : S8.L84.isType1430 i) :
    Nat.card S = 181440 ∨ Nat.card S = 50232960 ∨ Nat.card S = 1451520 ∨
      Nat.card S = 193709880 ∨ Nat.card S = 1056706560 := by
  cases i with
  | cyclic p hp => rcases h with h | h | h <;> first | exact h.elim | cases h
  | alternating n hn =>
    rcases h with h | h | h
    · have hn9 : n = 9 := h
      subst hn9
      left
      rw [Nat.card_congr φ.toEquiv, card_alt9]
    · cases h
    · exact h.elim
  | sporadic s =>
    rcases h with h | h | h
    · exact h.elim
    · have hs : s = TauCeti.SporadicName.J3 := by injection h
      subst hs
      right; left
      exact i112b_card_J3 φ
    · exact h.elim
  | lie j =>
    rcases h with h | h | h
    · cases h
    · cases h
    · rcases j with ⟨d, hv⟩
      cases d with
      | B n q =>
        rcases n with _ | _ | _ | _ | n
        · exact h.elim
        · exact h.elim
        · have hq : q.card = 8 := h
          right; right; right; right
          rw [H1431c.altS_card_lieB _ q hv φ, hq]
          decide
        · have hq : q.card = 2 := h
          right; right; left
          rw [H1431c.altS_card_lieB _ q hv φ, hq]
          decide
        · exact h.elim
      | A n q =>
        rcases n with _ | _ | n
        · exact h.elim
        · have hq : q.card = 729 := h
          right; right; right; left
          rw [H1431c.altS_card_lieA _ q hv φ, hq]
          decide
        · exact h.elim
      | _ => exact h.elim

private theorem i112b_card_isA6
    {S : Type} [Group S] [Finite S] (i : TauCeti.CFSGIndex)
    (φ : S ≃* i.Group) (h : S8.isA6 i) : Nat.card S = 360 := by
  cases i with
  | cyclic p hp => rcases h with h | h <;> exact h.elim
  | alternating n hn =>
    rcases h with h | h
    · have hn6 : n = 6 := h
      subst hn6
      rw [Nat.card_congr φ.toEquiv, ComponentClassification.CatalogueSchreierAlternating.DegreeSix.card_alternating_six]
    · exact h.elim
  | sporadic s => rcases h with h | h <;> exact h.elim
  | lie j =>
    rcases h with h | h
    · exact h.elim
    · rcases j with ⟨d, hv⟩
      cases d with
      | A n q =>
        rcases n with _ | _ | n
        · exact h.elim
        · have h9 : q.card = 9 := h
          rw [H1431c.altS_card_lieA _ q hv φ, h9]
          decide
        · exact h.elim
      | _ => exact h.elim

end CFSG.LocalAnalysis.GLTheoremA

namespace CFSG.LocalAnalysis.GLTheoremA

open CFSG.Open CFSG.HardMathSupport.Solomon.UniquenessMaximal CFSG.HardMathSupport.Solomon.Coordinator

private theorem i112b_L2_ne360
    (n : ℕ) (hn : n % 2 = 1) (hn1 : 1 < n) :
    2 ^ n * (4 ^ n - 1) ≠ 360 := by
  intro h
  have hn30 : n ≤ 30 := by
    by_contra hc
    push Not at hc
    have h2 : 2 ^ 31 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h4 : 16 ≤ 4 ^ n := by
      calc 16 = 4 ^ 2 := by norm_num
        _ ≤ 4 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 3 ≤ 4 ^ n - 1 := by omega
    have hbig : 2 ^ 31 * 3 ≤ 2 ^ n * (4 ^ n - 1) := Nat.mul_le_mul h2 h3
    rw [h] at hbig
    norm_num at hbig
  interval_cases n <;> first | omega

private theorem i112b_L2_ne_list
    (n : ℕ) (hn : n % 2 = 1) (hn1 : 1 < n)
    (h : 2 ^ n * (4 ^ n - 1) = 181440 ∨ 2 ^ n * (4 ^ n - 1) = 50232960 ∨
      2 ^ n * (4 ^ n - 1) = 1451520 ∨ 2 ^ n * (4 ^ n - 1) = 193709880 ∨
      2 ^ n * (4 ^ n - 1) = 1056706560) : False := by
  rcases h with h | h | h | h | h
  · exact i112b_L2_ne n hn hn1 181440 (Or.inl rfl) h
  · exact i112b_L2_ne n hn hn1 50232960 (Or.inr (Or.inl rfl)) h
  · exact i112b_L2_ne n hn hn1 1451520 (Or.inr (Or.inr (Or.inl rfl))) h
  · exact i112b_L2_ne n hn hn1 193709880 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) h
  · exact i112b_L2_ne n hn hn1 1056706560 (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) h

private theorem i112b_exc_ne_1430
    (x : ℕ)
    (hA : x = 360 ∨ x = 2520 ∨ x = 443520 ∨
      (∃ Q : ℕ, (Q % 9 = 4 ∨ Q % 9 = 7) ∧ x = CFSG.Open.orderA 2 Q) ∨
      (∃ Q : ℕ, (Q % 9 = 2 ∨ Q % 9 = 5) ∧ 3 ≤ Q ∧ x = CFSG.Open.orderTwistedA 2 Q))
    (hB : x = 181440 ∨ x = 50232960 ∨ x = 1451520 ∨ x = 193709880 ∨ x = 1056706560) : False := by
  rcases hA with h | h | h | ⟨Q, hQ, h⟩ | ⟨Q, hQ, hQ3, h⟩
  · rcases hB with h' | h' | h' | h' | h' <;> omega
  · rcases hB with h' | h' | h' | h' | h' <;> omega
  · rcases hB with h' | h' | h' | h' | h' <;> omega
  · exact i112b_orderA2_ne hQ x hB h.symm
  · exact i112b_orderTwistedA2_ne hQ hQ3 x hB h.symm

private theorem i112b_twoLocalRank_le_of_bound
    {X B : Subgroup G} (hB : IsElemAbelian 3 B)
    (hW : ∀ W U : Subgroup G, W ≤ X → IsElemAbelian 3 W → U ≤ X → U ≠ ⊥ → IsPGroup 2 U →
      W ≤ Subgroup.normalizer (U : Set G) → Nat.card W ≤ Nat.card B) :
    GLATwoLocalRank 3 ↥X ≤ CFSG.Open.pRank 3 B := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨m, hm⟩ := RankThreeUC.S15.two_le_pRank_centralizer_aux_card_pow Nat.prime_three hB
  have hBm : m ≤ CFSG.Open.pRank 3 B := CFSG.SectionRank.le_pRank (by norm_num) le_rfl hB hm
  refine le_trans ?_ hBm
  unfold GLATwoLocalRank CFSG.Open.twoLocalPrimeRank
  refine csSup_le' ?_
  rintro k ⟨H, ⟨P, hP1, hP2, rfl⟩, rfl⟩
  refine CFSG.SectionRank.pRank_le (by norm_num) ?_
  intro E hEH hE
  have hPG1 : P.map X.subtype ≠ ⊥ := fun h =>
    hP1 ((Subgroup.map_eq_bot_iff_of_injective P X.subtype_injective).1 h)
  have hPG2 : IsPGroup 2 (P.map X.subtype) := hP2.map X.subtype
  have hle := Subgroup.le_normalizer_map (H := P) X.subtype
  have hE' : IsElemAbelian 3 (E.map X.subtype) := CFSG.SectionRank.isElemAbelian_map hE X.subtype
  have hcard : Nat.card ↥(E.map X.subtype) = Nat.card ↥E :=
    Subgroup.card_map_of_injective X.subtype_injective
  have hEX : E.map X.subtype ≤ X := by
    rintro _ ⟨y, -, rfl⟩
    exact y.2
  have hPX : P.map X.subtype ≤ X := by
    rintro _ ⟨y, -, rfl⟩
    exact y.2
  have hEN : E.map X.subtype ≤ Subgroup.normalizer ((P.map X.subtype : Subgroup G) : Set G) :=
    (Subgroup.map_mono hEH).trans hle
  have hb := hW (E.map X.subtype) (P.map X.subtype) hEX hE' hPX hPG1 hPG2 hEN
  rw [hcard, hm] at hb
  exact hb

end CFSG.LocalAnalysis.GLTheoremA

namespace CFSG.LocalAnalysis.GLTheoremA.S8.L84

open CFSG.Open CFSG.Yardstones.Md0ec50421ce4 CFSG.LocalAnalysis.GLTheoremB
open CFSG.HardMathSupport.Timmesfeld.Coordinator
open CFSG.HardMathSupport.Solomon.LocalBalance CFSG.HardMathSupport.Timmesfeld.ComponentBalance
open CFSG.HardMathSupport.Solomon.Coordinator CFSG.HardMathSupport.Timmesfeld.Tables.Census
open CFSG.HardMathSupport.Solomon.UniquenessMaximal
open CFSG.LocalAnalysis.GLTheoremA

variable {G : Type} [Group G] [Finite G]

theorem i112At_holds
    (hsimple : IsSimpleGroup G) (hKP : CFSG.Open.IsKProper G) : I112At G := by
  unfold I112At
  intro X B L₁ hXK hBX hB hW hL hnB
  have hr : GLATwoLocalRank 3 ↥X ≤ CFSG.Open.pRank 3 B := i112b_twoLocalRank_le_of_bound hB hW
  obtain ⟨-, -, -, -, -, htype⟩ := i112c_full tables112_holds tableL2_unconditional tables112Types_holds
    hsimple hKP Nat.prime_three (by norm_num) hB hBX hr hL hnB
  obtain ⟨-, -, -, -, hcase⟩ := i112c_ext tables112_holds tableL2_unconditional tables112Types_holds
    tables112More_holds hsimple hKP Nat.prime_three (by norm_num) hB hBX hr hL hnB
  have hcase' : IsLTwoOddPow (barOf 3 L₁) ∨
      (∀ R : Subgroup G, R ≤ L₁ → IsPGroup 3 ↥R →
        (∀ S : Subgroup G, S ≤ L₁ → IsPGroup 3 ↥S → R ≤ S → S = R) → IsThreeOnePlusTwo R) := by
    rcases hcase with h | ⟨-, -, hR⟩
    · exact Or.inl h
    · exact Or.inr fun R h1 h2 h3 => (hR R h1 h2 h3).1
  have hQ := isQuasisimple_pQuot_of_glaPComponent Nat.prime_three hL
  refine ⟨?_, ?_, fun W hWL hW' => i112b_card_le_nine hcase' hWL hW', ?_⟩
  ·
    rintro ⟨⟨i, hi, ⟨φ⟩⟩, hz⟩
    rcases htype with h2 | h2
    · obtain ⟨n, hn2, hn1, hcardL2⟩ := card_of_isLTwoOddPow h2
      have h1 := Subgroup.card_mul_index (Subgroup.center (barOf 3 L₁))
      rw [hz, one_mul] at h1
      have hPS : Nat.card (PSimple 3 L₁) = Nat.card (barOf 3 L₁) := h1
      have h360 := i112b_card_isA6 i φ hi
      rw [hPS, hcardL2] at h360
      exact i112b_L2_ne360 n hn2 hn1 h360
    · have hex := isExcShape_of_types hQ h2
      have := hex.1
      exact absurd (hz.symm.trans this) (by norm_num)
  ·
    rintro ⟨j, hj, ⟨φ⟩⟩
    rcases htype with h2 | h2
    · obtain ⟨n, hn2, hn1, hcardL2⟩ := card_of_isLTwoOddPow h2
      have hcen : Subgroup.center (barOf 3 L₁) = ⊥ := by
        rw [Subgroup.eq_bot_iff_forall]
        intro z hz
        exact Lemma26Ns.central_eq_one_of_isLTwoOddPow h2 z (fun w => Subgroup.mem_center_iff.1 hz w)
      have hc1 : Nat.card ↥(Subgroup.center (barOf 3 L₁)) = 1 := by rw [hcen, Subgroup.card_bot]
      have h1 := Subgroup.card_mul_index (Subgroup.center (barOf 3 L₁))
      rw [hc1, one_mul] at h1
      have hPS : Nat.card (PSimple 3 L₁) = Nat.card (barOf 3 L₁) := h1
      have hN := i112b_card_of_isType1430 j φ hj
      rw [hPS, hcardL2] at hN
      exact i112b_L2_ne_list n hn2 hn1 hN
    · obtain ⟨-, ⟨i, hi, ⟨ψ⟩⟩⟩ := isExcShape_of_types hQ h2
      have hA := i112b_card_of_excIndex i ψ hi
      have hB := i112b_card_of_isType1430 j φ hj
      exact i112b_exc_ne_1430 _ hA hB
  ·
    intro b hb hbn J hJ
    obtain ⟨hcomp, ⟨e⟩⟩ := i112c_layer_G tables112_holds tableL2_unconditional tables112Types_holds
      tables112More_holds hsimple hKP hB hBX hr hL hnB hb hbn
    rw [I113.closureIn_eq_bClosure] at hJ
    have hJeq : J = GLAPLayer 3 (bClosure B L₁ ⊓ Subgroup.centralizer ({b} : Set G)) :=
      Lemma53Ns.glaPComponent_eq_of_le Nat.prime_three hJ hcomp (le_sSup hJ)
    subst hJeq
    exact ⟨e.trans (QuotientGroup.congr _ _ (quotEquivBarX Nat.prime_three hL.1 hL.2.1)
      (Subgroup.map_center_eq _)).symm⟩

end CFSG.LocalAnalysis.GLTheoremA.S8.L84
