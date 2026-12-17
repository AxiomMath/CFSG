module

public import CFSG.RankThree.PartTwo.Sec15.Liebeck155R1T150LieChev
public import CFSG.RankThree.PartTwo.Sec4.Ronan148LComp
import CFSG.RankThree.PartTwo.Sec4.Ronan148LH1
import CFSG.LocalAnalysis.StandardType.GGStructSOnePrimeCent
import CFSG.Quasithin.Background.C126RFSurj
public import CFSG.HardMathSupport.Solomon.Coordinator.LieComp.Export
public import CFSG.RankThree.PartTwo.Sec15.Liebeck155R1T150Core
public import CFSG.LocalAnalysis.GLTheoremA.CatA.I142TInd
public import CFSG.LocalAnalysis.StandardType.GGStructSOneHolds
import CFSG.Shared.LocalAnalysis.StandardType.GGStructSOnePrimeCent

public section

namespace CFSG.RankThree.PartTwo.Sec15.Liebeck155R1T150

open CFSG CFSG.RankThree.PartTwo CFSG.RankThree.PartTwo.Sec4
open CFSG.RankThree.PartTwo.Sec4.Ronan148L
open CFSG.HardMathSupport.Solomon.Coordinator CFSG.HardMathSupport.Solomon.LocalBalance
open scoped commutatorElement

@[expose] def NoCompAtFor (J : Type) [Group J] {S : Type} [Group S] (β : MulAut S) : Prop :=
  ∀ E : Subgroup S, CFSG.Open.IsComponentOf E (Sec4.autFix β) →
    IsEmpty (↥E ⧸ Subgroup.center ↥E ≃* J)

theorem k150_noCompAt_of_data {J : Type} [Group J] (hF : K150Facts J) {S : Type} [Group S]
    [Finite S] {β : MulAut S} {q : ℕ}
    (h : ∀ E : Subgroup S, CFSG.Open.GLAPComponent 3 (Lemma510Ns.fixSub β) E →
      LieComp.LieCompData q (barOf 3 E)) : NoCompAtFor J β := by
  intro E hE
  refine ⟨fun e => ?_⟩
  have hEo : CFSG.Open.IsQuasisimple ↥E := hE.2.2
  have h3 : 3 ∣ Nat.card E := by
    have h3Q : 3 ∣ Nat.card (↥E ⧸ Subgroup.center ↥E) := by
      rw [Nat.card_congr e.toEquiv]
      exact hF.three_dvd
    exact h3Q.trans (Subgroup.card_quotient_dvd_card _)
  have hd := h E (by rw [← autFix_eq_fixSub]; exact glaPComponent_three_of_isComponentOf hE h3)
  obtain ⟨e₁⟩ := LocalAnalysis.GLTheoremB.MovingAround.Claims126.nonempty_quot_center_quot hEo.1 (CFSG.Open.GLAPPrimeCore 3 ↥E)
    (HardMathSupport.Solomon.Coordinator.i253_primeCore_le_center hEo h3)
  exact hF.not_chev q (LocalAnalysis.GLTheoremA.I141F.isChevSimple_congr' (e₁.trans e) hd.chev)

theorem k150_goodAll_of_layer {J : Type} [Group J] (hF : K150Facts J) {S : Type} [Group S]
    [Finite S] {β : MulAut S} (hN : NoCompAtFor J β) (hL : PerfectInLayer β) :
    GoodAllFor J (Sec4.autFix β) := by
  intro P hPC hPs hPp N hNn
  refine ⟨fun e => ?_⟩
  have hfix : Sec4.autFix β = fixSubgroup β := Subgroup.ext fun _ => Iff.rfl
  have hle : P ≤ CFSG.Open.GLALayer (Sec4.autFix β) := by
    rw [hfix]
    exact hL P (hPC.trans hfix.le) (Subgroup.isPerfect_iff.mp hPp)
  have := hF.simple
  obtain ⟨E, hE, -, ⟨e'⟩⟩ := Sylow155R3.exists_component_quot_of_perfect_subnormal_le_layer hF.center
    hPC hPs hPp hle (e.toMonoidHom.comp (QuotientGroup.mk' N))
    (e.surjective.comp (QuotientGroup.mk'_surjective N))
  exact (hN E hE).false e'

theorem k150_rowAll_of_lie {J : Type} [Group J] (hF : K150Facts J) (hLSC : LieSemisimpleCent)
    (hLC : LieComp.LieCompAll) {X : Type} [Group X] (idx : TauCeti.ValidLieTypeIndex)
    (hchar : idx.1.characteristic ≠ 3)
    (hX : Nonempty (X ≃* (TauCeti.CFSGIndex.lie idx).Group)) : RowAllOfK150 J X := by
  intro S _ _ hs hna ⟨eS⟩ σ h3 h1
  obtain ⟨eX⟩ := hX
  have he : Nonempty (S ≃* (TauCeti.CFSGIndex.lie idx).Group) := ⟨eS.trans eX⟩
  exact k150_goodAll_of_layer hF
    (k150_noCompAt_of_data hF fun E hE => (hLC S hs hna idx he σ h3 E hE).1)
    (hLSC S hs hna idx he 3 Nat.prime_three (by norm_num) (Ne.symm hchar) σ h3 h1)

end CFSG.RankThree.PartTwo.Sec15.Liebeck155R1T150
