module

public import CFSG.HardMathSupport.Timmesfeld.Tables.T1b.Easy
public import CFSG.HardMathSupport.Timmesfeld.Tables.T1b.Bridge
public import CFSG.HardMathSupport.Timmesfeld.Tables.T1b.Chain
import CFSG.Models.Transport

public section

namespace CFSG.HardMathSupport.Timmesfeld.Tables.T1b

open CFSG.Assembly.LowTwoRank CFSG.HardMathSupport.Timmesfeld.Coordinator

theorem exists_blueprintLieModel
    {L : Type} [Group L] (hLC : LieCentralQuotient L) :
    ∃ (t : StatedLieTag) (n r f : ℕ),
      CFSG.Blueprint.LieModel (L ⧸ Subgroup.center L) t n r f := by
  obtain ⟨idx, ⟨e⟩⟩ := hLC
  obtain ⟨t, n, r, f, hm⟩ := CFSG.HardMathSupport.Timmesfeld.Tables.Multiplier.exists_lieModel idx
  exact ⟨t, n, r, f, blueprintLieModel_of_models (Models.LieModel.of_mulEquiv e.symm hm)⟩

@[expose] def T1bLieHard : Prop :=
  ∀ (L : Type) [Group L] [Finite L], LieCentralQuotient L → CFSG.Open.IsQuasisimple L →
    CFSG.Open.IsKGroup L → ∀ p : ℕ, p.Prime → p ≠ 2 →
      (CFSG.Open.pRank p (⊤ : Subgroup L) < 7 ∨ p ∣ Nat.card (Subgroup.center L)) →
      (∃ (t : StatedLieTag) (n r f : ℕ),
        CFSG.Blueprint.LieModel (L ⧸ Subgroup.center L) t n r f ∧ ¬ OutEasy p t n r f) →
      CFSG.Open.pRank p (⊤ : Subgroup (MulAut L)) ≤ CFSG.Open.pRank p (⊤ : Subgroup L) + 1

theorem t1bLie_of_hard
    (hCov : LieCoverRank) (hHard : T1bLieHard) : T1bLie := by
  intro L _ _ hLC hq hK p hp hp2 hcond
  obtain ⟨t, n, r, f, hm⟩ := exists_blueprintLieModel hLC
  by_cases hE : OutEasy p t n r f
  swap
  · exact hHard L hLC hq hK p hp hp2 hcond ⟨t, n, r, f, hm, hE⟩
  have hcen := LocalAnalysis.GLTheoremA.Y10F.center_centerQuot_eq_bot hq
  have hchain := outPChain_of_lieModel hp hp2 hm hE
  have h1 := pRank_mulAut_le_of_outPChain hp hcen hchain
  have h2 := pRank_mulAut_le_mulAut_centerQuotient hq.1 hp
  have h3 : CFSG.Open.pRank p (⊤ : Subgroup (L ⧸ Subgroup.center L)) ≤
      CFSG.Open.pRank p (⊤ : Subgroup L) := by
    by_cases hZ : p ∣ Nat.card (Subgroup.center L)
    · exact hCov L hq hLC p hp hp2 hZ
    · exact pRank_centerQuotient_le_of_not_dvd hp hZ
  omega

end CFSG.HardMathSupport.Timmesfeld.Tables.T1b
