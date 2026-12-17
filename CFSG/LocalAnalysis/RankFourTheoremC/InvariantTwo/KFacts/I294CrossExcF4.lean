module

public import CFSG.LocalAnalysis.RankFourTheoremC.InvariantTwo.KFacts.I294CrossFamilies
public import CFSG.LocalAnalysis.RankFourTheoremC.InvariantTwo.KFacts.I294CrossExcToral
import CFSG.RankThree.PartOne.K133H.F4Weyl
import CFSG.HardMathSupport.Cooperstein.Coordinator.FFExclusionsTwo
import CFSG.Mathlib.Data.Nat.Prime.Defs
import CFSG.Shared.Monster.B.Geometry.F4Weyl

public section

namespace CFSG.LocalAnalysis.RankFourTheoremC

open CFSG.Open Subgroup CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley

section F4


theorem crossSylowAbelianAt_F4 {q : TauCeti.PrimePower}
    (hv : (TauCeti.LieTypeIndex.F4 q).Valid) : CrossSylowAbelianAt ⟨.F4 q, hv⟩ := by
  intro p hp hp5 hdp L _ _ hs ⟨e⟩ P
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.p.Prime := ⟨q.prime_p⟩
  have hdp' : q.p ≠ p := by simpa using hdp
  have hK : Nat.card (GaloisField q.p q.exponent) = q.card := by
    rw [GaloisField.card _ _ q.exponent_pos.ne', TauCeti.PrimePower.card_def]
  have hb : Nonempty (AdjointQuotient .F4 (GaloisField q.p q.exponent) ≃*
      TauCeti.ValidLieTypeIndex.Group ⟨.F4 q, hv⟩) := by
    by_cases hq : q.p = 2
    · exact CFSG.TauCetiBridge.Even.untwistedBridgeEven_F4 q hv hq _ hK
    · exact CFSG.TauCetiBridge.untwistedBridge_F4 q hv hq _ hK
  obtain ⟨φ⟩ := hb
  have hpK : ¬ p ∣ Nat.card (GaloisField q.p q.exponent) := by
    rw [hK, TauCeti.PrimePower.card_def]
    exact not_dvd_pow hp q.prime_p hdp'
  exact isMulCommutative_sylow_of_mulEquiv (e.trans φ.symm)
    (isMulCommutative_sylow_of_surjective (QuotientGroup.mk' _) (QuotientGroup.mk'_surjective _)
      (fun S => isMulCommutative_sylow_adjointGroup hp
        (crossExc_not_dvd_card_weylGroup_F4 hp hp5) hpK S)) P

theorem crossSylowAbelianAt_reeF4 {m : ℕ} (hv : (TauCeti.LieTypeIndex.reeF4 m).Valid) :
    CrossSylowAbelianAt ⟨.reeF4 m, hv⟩ := by
  intro p hp hp5 hdp L _ _ hs ⟨e⟩ P
  have : Fact p.Prime := ⟨hp⟩
  have hdp' : 2 ≠ p := by simpa using hdp
  obtain ⟨-, a, -, K, _, _, hK, ⟨e'⟩⟩ :=
    CFSG.HardMathSupport.Cooperstein.Coordinator.reeTitsModel_reeF4_of_lie hv e
  have hpK : ¬ p ∣ Nat.card K := by
    rw [hK]
    exact not_dvd_pow hp Nat.prime_two hdp'
  exact isMulCommutative_sylow_of_mulEquiv e'
    (fun R => isMulCommutative_sylow_derivedCentralQuotient inf_le_left hp
      (crossExc_not_dvd_card_weylGroup_F4 hp hp5) hpK R) P

end F4

end CFSG.LocalAnalysis.RankFourTheoremC
