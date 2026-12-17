module

public import CFSG.Open.StandardComponentRecognitionMilestoneDefs
import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.PCore.PPrimeCore

namespace CFSG.LocalAnalysis.EvenBN.GMSK

public theorem odd_card_standardComponentOddCore (H : Type*) [Group H] [Finite H] :
    Odd (Nat.card (CFSG.Open.standardComponentOddCore H)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [EvenSporadicStandard.TwoB.standardComponentOddCore_eq_pPrimeCore]
  exact Nat.coprime_two_left.1 CFSG.pPrimeCore_coprime_card

end CFSG.LocalAnalysis.EvenBN.GMSK
