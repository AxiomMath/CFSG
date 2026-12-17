module

public import CFSG.LocalAnalysis.GLTheoremA.CatA.I112a
public import CFSG.LocalAnalysis.GLTheoremA.S12.Inputs122
public import CFSG.LocalAnalysis.GLTheoremA.CatA.I112DiagChev
public import CFSG.LocalAnalysis.GLTheoremA.CatA.I112DiagL2
import CFSG.Mathlib.GroupTheory.Abelianization.Finite
import CFSG.Shared.HardMathSupport.Solomon.Coordinator.Defs

public section

namespace CFSG.LocalAnalysis.GLTheoremA

open CFSG.Open CFSG.Yardstones.Md0ec50421ce4 CFSG.LocalAnalysis.GLTheoremB
  CFSG.HardMathSupport.Timmesfeld.ComponentBalance CFSG.HardMathSupport.Timmesfeld.LinearRank
  CFSG.Assembly.LowTwoRank
open CFSG.LocalAnalysis.GLTheoremA.S10

section Layer

open CFSG.Open CFSG.Yardstones.Md0ec50421ce4 CFSG.LocalAnalysis.GLTheoremB
  CFSG.HardMathSupport.Solomon.LocalBalance CFSG.HardMathSupport.Timmesfeld.ComponentBalance
  CFSG.HardMathSupport.Solomon.Coordinator

variable {G : Type} [Group G] [Finite G]


end Layer

section Diag2


theorem i112d_diag2 {G : Type} [Group G] [Finite G] {X K B : Subgroup G}
    (hK : GLAPComponent 3 X K) (hB : IsElemAbelian 3 B) (hchev : IsChevSimple 2 (PSimple 3 K))
    (hinn : InnDiagOn 3 B K) (hcard : 3 ^ 2 * Nat.card ↥(B ⊓ centModSubgroup 3 K) ≤ Nat.card B)
    (hZ : Subgroup.center (PQuot 3 K) = ⊥) {i : TauCeti.CFSGIndex} (hi : weakExcIndex i)
    (e : PQuot 3 K ≃* i.Group) : catalogIs (PSimple 3 K) diag2Index := by
  have eS : PSimple 3 K ≃* PQuot 3 K :=
    (QuotientGroup.quotientMulEquivOfEq hZ).trans QuotientGroup.quotientBot
  have hZ' : Subgroup.center (PSimple 3 K) = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [Subgroup.mem_center_iff] at hx
    have hx' : eS x ∈ Subgroup.center (PQuot 3 K) := by
      rw [Subgroup.mem_center_iff]
      intro y
      obtain ⟨y', rfl⟩ := eS.surjective y
      rw [← map_mul, ← map_mul, hx y']
    have hx'' : eS x ∈ (⊥ : Subgroup (PQuot 3 K)) := by
      rw [← hZ]
      exact hx'
    rw [Subgroup.mem_bot] at hx'' ⊢
    exact eS.injective (by rw [hx'', map_one])
  have e' : PSimple 3 K ≃* i.Group := eS.trans e
  rcases hi with hi | hi
  · cases i with
    | cyclic p hp => exact hi.elim
    | alternating n hn =>
      have h67 : n = 6 ∨ n = 7 := hi
      rcases h67 with rfl | rfl
      · exact ⟨.alternating 6 hn, Or.inr rfl, ⟨e'⟩⟩
      · exact (i112d_not_chev_alt7 e' hchev).elim
    | sporadic s =>
      have hs : s = .M22 := hi
      subst hs
      exact (i112d_not_chev_m22 e' hchev).elim
    | lie d =>
      obtain ⟨d, hv⟩ := d
      cases d with
      | A r q =>
        match r, hv, hi, e' with
        | 2, hv, hi, e' =>
          have hi' : q.card % 9 = 4 ∨ q.card % 9 = 7 := hi
          have hp2 := i112d_chev_A2_char q hv hi' e' hchev
          have hqc : q.card = 2 ^ q.exponent := by rw [TauCeti.PrimePower.card_def, hp2]
          rw [hqc] at hi'
          exact ⟨.lie ⟨.A 2 q, hv⟩, Or.inl ⟨hp2, (i112d_two_pow_mod_nine_A _).1 hi'⟩, ⟨e'⟩⟩
        | 0, _, hi, _ => exact (show False from hi).elim
        | 1, _, hi, _ => exact (show False from hi).elim
        | n + 3, _, hi, _ => exact (show False from hi).elim
      | twistedA r q =>
        match r, hv, hi, e' with
        | 2, hv, hi, e' =>
          have hi' : q.card % 9 = 2 ∨ q.card % 9 = 5 := hi
          have hp2 := i112d_chev_twistedA2_char q hv hi' e' hchev
          have hqc : q.card = 2 ^ q.exponent := by rw [TauCeti.PrimePower.card_def, hp2]
          rw [hqc] at hi'
          exact ⟨.lie ⟨.twistedA 2 q, hv⟩, Or.inl ⟨hp2, (i112d_two_pow_mod_nine_U _).1 hi'⟩,
            ⟨e'⟩⟩
        | 0, _, hi, _ => exact (show False from hi).elim
        | 1, _, hi, _ => exact (show False from hi).elim
        | n + 3, _, hi, _ => exact (show False from hi).elim
      | _ => exact (show False from hi).elim
  · exfalso
    cases i with
    | cyclic _ _ => exact hi.elim
    | alternating _ _ => exact hi.elim
    | sporadic _ => exact hi.elim
    | lie d =>
      obtain ⟨d, hv⟩ := d
      cases d with
      | A r q =>
        match r, hv, hi, e' with
        | 1, hv, hi, e' =>
          obtain ⟨h2, h3, h4⟩ := hi
          obtain ⟨p, n, hp, hn⟩ := q
          obtain rfl : p = 2 := h2
          have hL2 : IsL2TwoPowOdd (PSimple 3 K) :=
            ⟨n, h3, h4, ⟨e'.trans
              (CFSG.ClassicalModels.linearCatalogCandidateEquivPSL 1 ⟨2, n, hp, hn⟩ hv)⟩⟩
          exact i112d_l2_false hK hB hinn hcard hZ' hL2
        | 0, _, hi, _ => exact hi.elim
        | n + 2, _, hi, _ => exact hi.elim
      | _ => exact hi.elim

end Diag2

section Main

open CFSG.HardMathSupport.Solomon.LocalBalance CFSG.HardMathSupport.Solomon.Coordinator
open CFSG.HardMathSupport.Timmesfeld.Coordinator CFSG.HardMathSupport.Timmesfeld.Tables.Census


theorem i112DiagAt_holds
    (G : Type) [Group G] [Finite G] : I112DiagAt G := by
  intro p X B M K b hp hp2 hX hB hBX hr hM hbB hbn hK hchev hinn hcard
  have hnM : ¬ B ≤ Subgroup.normalizer (M : Set G) := fun h => hbn (h hbB)
  obtain ⟨rfl, hall⟩ := i112StarAt_holds G p hp hp2 X B M hX hBX hB hr hM hnM
  have hcat := hall b hbB hbn K hK
  have hK' : GLAPComponent 3 (bClosure B M ⊓ Subgroup.centralizer ({b} : Set G)) K := by
    rw [← I113.closureIn_eq_bClosure]
    exact hK
  obtain ⟨hcomp, -, hsimp⟩ := cat_layer_G tables112_holds tableL2_unconditional
    tables112Types_holds tables112More_holds hX hB hBX hr hM hnM hbB hbn
  have hKeq : K = GLAPLayer 3 (bClosure B M ⊓ Subgroup.centralizer ({b} : Set G)) :=
    Lemma53Ns.glaPComponent_eq_of_le Nat.prime_three hK' hcomp (le_sSup hK')
  have hQsimp := isQuasisimple_pQuot_of_glaPComponent Nat.prime_three hK
  have hs : IsSimpleGroup (PQuot 3 K) := by
    subst hKeq
    exact hsimp
  have hZ : Subgroup.center (PQuot 3 K) = ⊥ := by
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center (PQuot 3 K)) with h | h
    · exact h
    · exfalso
      have hsub : Subsingleton (PQuot 3 K ⧸ Subgroup.center (PQuot 3 K)) := by
        rw [h]
        exact QuotientGroup.subsingleton_quotient_top
      have := hQsimp.2.toNontrivial
      exact not_subsingleton _ hsub
  refine ⟨rfl, ?_, hZ⟩
  obtain ⟨i, hi, ⟨e⟩⟩ := hcat
  exact i112d_diag2 hK hB hchev hinn hcard hZ hi e

end Main

end CFSG.LocalAnalysis.GLTheoremA
