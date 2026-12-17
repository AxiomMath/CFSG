module

public import CFSG.Open.FusionDefs
import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.PCore.PPrimeCore

namespace CFSG.CGT.Timmesfeld75
open CFSG.Open
open scoped MatrixGroups

public theorem odd_card_fusionOddCore (X : Type*) [Group X] [Finite X] :
    Odd (Nat.card (fusionOddCore X)) := by
  have h : fusionOddCore X = pPrimeCore 2 X := by
    unfold fusionOddCore pPrimeCore
    congr 1
    ext K
    simp [Nat.coprime_two_left]
  rw [h]
  exact Nat.coprime_two_left.1 (pPrimeCore_coprime_card (p := 2) (G := X))

end CFSG.CGT.Timmesfeld75
