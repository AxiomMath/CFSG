module

public import CFSG.RankThree.PartTwo.Sec15.Sylow155R3K9Core
public import CFSG.RankThree.PartTwo.Sec4.Ronan148LComp
public import CFSG.HardMathSupport.Solomon.Coordinator.I14_20LieEnd
import CFSG.RankThree.PartTwo.Sec4.Ronan148LH1
import CFSG.LocalAnalysis.StandardType.GGStructSOnePrimeCent
import CFSG.LocalAnalysis.GLTheoremA.CatA.I1416QSporThreeSmall
import CFSG.LocalAnalysis.GLTheoremA.CatA.I1416SporOrderDvd604800
import CFSG.Quasithin.Background.C126RFSurj
public import CFSG.HardMathSupport.Solomon.Coordinator.LieComp.Export
public import CFSG.LocalAnalysis.GLTheoremA.CatA.I142TInd
public import CFSG.LocalAnalysis.StandardType.GGStructSOneHolds
import CFSG.Shared.LocalAnalysis.GLTheoremA.CatA.I1416QSporThreeSmall
import CFSG.Shared.LocalAnalysis.StandardType.GGStructSOnePrimeCent

public section

namespace CFSG.RankThree.PartTwo.Sec15.Sylow155R3

open CFSG CFSG.RankThree.PartTwo CFSG.RankThree.PartTwo.Sec4
open CFSG.RankThree.PartTwo.Sec4.Ronan148L
open CFSG.HardMathSupport.Solomon.Coordinator CFSG.HardMathSupport.Solomon.LocalBalance
open scoped commutatorElement

structure K9J2Facts : Prop where
  simple : IsSimpleGroup Blueprint.NativeSporadic.J2
  center : Subgroup.center Blueprint.NativeSporadic.J2 = ⊥

theorem exists_component_J2_of_perfect_subnormal_le_layer (hJ : K9J2Facts)
    {G : Type} [Group G] [Finite G] {X P : Subgroup G} (hPX : P ≤ X)
    (hsn : (P.subgroupOf X).IsSubnormal) (hP : Group.IsPerfect P)
    (hle : P ≤ CFSG.Open.GLALayer X) (N : Subgroup P) [N.Normal]
    (e : P ⧸ N ≃* Blueprint.NativeSporadic.J2) :
    ∃ E : Subgroup G, CFSG.Open.IsComponentOf E X ∧ E ≤ P ∧
      Nonempty (E ⧸ Subgroup.center E ≃* Blueprint.NativeSporadic.J2) := by
  have := hJ.simple
  exact exists_component_quot_of_perfect_subnormal_le_layer hJ.center hPX hsn hP hle
    (e.toMonoidHom.comp (QuotientGroup.mk' N))
    (e.surjective.comp (QuotientGroup.mk'_surjective N))

@[expose] def NoJ2At {S : Type} [Group S] (β : MulAut S) : Prop :=
  ∀ J : Subgroup S, CFSG.Open.IsComponentOf J (Sec4.autFix β) →
    IsEmpty (↥J ⧸ Subgroup.center ↥J ≃* Blueprint.NativeSporadic.J2)

theorem noJ2At_of_data {S : Type} [Group S] [Finite S] {β : MulAut S} {q : ℕ}
    (hb : LieOrderBridge)
    (h : ∀ J : Subgroup S, CFSG.Open.GLAPComponent 3 (Lemma510Ns.fixSub β) J →
      LieComp.LieCompData q (barOf 3 J)) : NoJ2At β := by
  intro J hJ
  refine ⟨fun e => ?_⟩
  have hJo : CFSG.Open.IsQuasisimple ↥J := hJ.2.2
  have h3 : 3 ∣ Nat.card J := by
    have h3Q : 3 ∣ Nat.card (↥J ⧸ Subgroup.center ↥J) := by
      rw [Nat.card_congr e.toEquiv, KFacts.KS14.card_nativeJ2]
      norm_num
    exact h3Q.trans (Subgroup.card_quotient_dvd_card _)
  have hd := h J (by rw [← autFix_eq_fixSub]; exact glaPComponent_three_of_isComponentOf hJ h3)
  obtain ⟨e₁⟩ := LocalAnalysis.GLTheoremB.MovingAround.Claims126.nonempty_quot_center_quot hJo.1 (CFSG.Open.GLAPPrimeCore 3 ↥J)
    (HardMathSupport.Solomon.Coordinator.i253_primeCore_le_center hJo h3)
  exact k9_not_isChevSimple_J2 hb (MulEquiv.refl _) q
    (LocalAnalysis.GLTheoremA.I141F.isChevSimple_congr' (e₁.trans e) hd.chev)

theorem goodJ2_of_layer (hJ : K9J2Facts) {S : Type} [Group S] [Finite S] {β : MulAut S}
    (hN : NoJ2At β) (hL : PerfectInLayer β) : GoodJ2 (Sec4.autFix β) := by
  intro P hPC hPs hPp N hNn
  refine ⟨fun e => ?_⟩
  have hfix : Sec4.autFix β = fixSubgroup β := Subgroup.ext fun _ => Iff.rfl
  have hle : P ≤ CFSG.Open.GLALayer (Sec4.autFix β) := by
    rw [hfix]
    exact hL P (hPC.trans hfix.le) (Subgroup.isPerfect_iff.mp hPp)
  obtain ⟨E, hE, -, ⟨e'⟩⟩ :=
    exists_component_J2_of_perfect_subnormal_le_layer hJ hPC hPs hPp hle N e
  exact (hN E hE).false e'

theorem rowOfK9_of_lie (hJ : K9J2Facts) (hb : LieOrderBridge) (hLSC : LieSemisimpleCent)
    (hLC : LieComp.LieCompAll) {X : Type} [Group X] (idx : TauCeti.ValidLieTypeIndex)
    (hchar : idx.1.characteristic ≠ 3)
    (hX : Nonempty (X ≃* (TauCeti.CFSGIndex.lie idx).Group)) : RowOfK9 X := by
  intro S _ _ hs hna ⟨eS⟩ σ h3 h1
  obtain ⟨eX⟩ := hX
  have he : Nonempty (S ≃* (TauCeti.CFSGIndex.lie idx).Group) := ⟨eS.trans eX⟩
  exact goodJ2_of_layer hJ
    (noJ2At_of_data hb fun J hJ' => (hLC S hs hna idx he σ h3 J hJ').1)
    (hLSC S hs hna idx he 3 Nat.prime_three (by norm_num) (Ne.symm hchar) σ h3 h1)

end CFSG.RankThree.PartTwo.Sec15.Sylow155R3
