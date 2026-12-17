module

public import CFSG.LocalAnalysis.GLTheoremA.CatA.F151Defs
import CFSG.Adapters.TauCetiLieModels
public import CFSG.LocalAnalysis.GLTheoremA.CatA.MIAut
import CFSG.Shared.LocalAnalysis.GLTheoremA.CatA.MIAut

public section

namespace CFSG.LocalAnalysis.GLTheoremA.F151

open TauCeti
open CFSG.Open CFSG.Yardstones.Md0ec50421ce4
open CFSG.LocalAnalysis.GLTheoremA.S10

private theorem shapeModelAt_symp_of_catalog {S : Type} [Group S] [Finite S] {p : ℕ}
    (hIso : ShapeModelIso) (hSymp : SympModel) (hp : p.Prime) (hp2 : p ≠ 2)
    (hcat : catalogIs S (onLie (CharTwoOf isSympIdx))) : ShapeModelAt S p := by
  obtain ⟨i, hi, ⟨e0⟩⟩ := hcat
  cases i with
  | cyclic n' hn' => exact hi.elim
  | alternating n' hn' => exact hi.elim
  | sporadic s => exact hi.elim
  | lie j =>
      obtain ⟨d, hv⟩ := j
      cases d with
      | A r q => exact absurd hi.1 (by simp [isSympIdx])
      | twistedA r q => exact absurd hi.1 (by simp [isSympIdx])
      | B r q =>
          have hq2 : q.p = 2 := by simpa using hi.2
          rcases CFSG.Models.lieModel_B r q hv (MulEquiv.refl _) with hPSp | hOdd
          · rw [hq2] at hPSp
            have hclass : StatedClassicalModel
                (ValidLieTypeIndex.Group ⟨LieTypeIndex.B r q, hv⟩) .PSp r 2 q.exponent := by
              rcases hPSp.2 with h | ⟨-, dd, hnt, -⟩
              · exact h
              · exact absurd hnt (HardMathSupport.Dickson.DefCharOuter.SymplecticAux.not_namesTag_psp dd.1 2 q.exponent)
            obtain ⟨hadm, K, hKfield, hKfin, hcard, ⟨e1⟩⟩ := hclass
            let : Field K := hKfield
            let : Finite K := hKfin
            have : CharP K 2 := by
              have : Fintype K := Fintype.ofFinite K
              exact charP_of_card_eq_prime_pow (p := 2) (R := K)
                (by rw [← Nat.card_eq_fintype_card]; exact hcard)
            have hbot : (StatedScalars (Fin r ⊕ Fin r) K).subgroupOf (StatedSp r K) = ⊥ :=
              CFSG.Open.StatedAPI.statedScalars_subgroupOf_statedSp_eq_bot
            have e2 : StatedProj (StatedSp r K) ≃* ↥(StatedSp r K) :=
              (QuotientGroup.quotientMulEquivOfEq hbot).trans QuotientGroup.quotientBot
            have full : S ≃* ↥(CFSG.Assembly.LargeEvenSpGroup K r) :=
              e0.trans (e1.trans e2)
            have h2r : 2 ≤ r := hadm.2.2.1
            have hne : ¬ (r = 2 ∧ Nat.card K = 2) := fun hc =>
              hadm.2.2.2 (by rw [hc.1, hcard.symm, hc.2])
            have hSympK : ShapeModelAt ↥(CFSG.Assembly.LargeEvenSpGroup K r) p :=
              hSymp r q.exponent K h2r hne hcard p hp hp2
            exact hIso markTransport_holds (↥(CFSG.Assembly.LargeEvenSpGroup K r)) S
              full.symm p hSympK
          · exact absurd hq2 hOdd.1.2.2.2
      | C r q =>
          have hq2 : q.p = 2 := by simpa using hi.2
          have hC : q.p ≠ 2 := by
            have h := (LieTypeIndex.valid_iff (.C r q)).mp hv
            exact ((LieTypeIndex.inStandardRange_iff (.C r q)).mp h.1).2
          exact absurd hq2 hC
      | D r q => exact absurd hi.1 (by simp [isSympIdx])
      | twistedD r q => exact absurd hi.1 (by simp [isSympIdx])
      | E6 q => exact absurd hi.1 (by simp [isSympIdx])
      | E7 q => exact absurd hi.1 (by simp [isSympIdx])
      | E8 q => exact absurd hi.1 (by simp [isSympIdx])
      | F4 q => exact absurd hi.1 (by simp [isSympIdx])
      | G2 q => exact absurd hi.1 (by simp [isSympIdx])
      | twistedE6 q => exact absurd hi.1 (by simp [isSympIdx])
      | trialityD4 q => exact absurd hi.1 (by simp [isSympIdx])
      | suzuki m => exact absurd hi.1 (by simp [isSympIdx])
      | reeG2 m => exact absurd hi.1 (by simp [isSympIdx])
      | reeF4 m => exact absurd hi.1 (by simp [isSympIdx])
      | tits => exact absurd hi.1 (by simp [isSympIdx])

theorem sympTrans_holds : SympTrans := by
  unfold SympTrans
  intro hIso hSymp
  unfold SimpleModel
  intro S _ _ p hp hp2 hcat _
  exact shapeModelAt_symp_of_catalog hIso hSymp hp hp2 hcat

end CFSG.LocalAnalysis.GLTheoremA.F151

end
