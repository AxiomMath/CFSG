module

public import CFSG.RankThree.PartTwo.NotationBlocks
import CFSG.RankThree.PartTwo.Sec19.SimsTheoremCOmegaBridge

namespace CFSG.CGT.Foote82.MC2
open CFSG.RankThree.PartTwo
open CFSG.RankThree.PartTwo.Sec19.SimsTheoremC

public theorem card_omegaMinusTwo_two : Nat.card ↥(omegaMinusTwo 2) = 25920 := by
  have h := card_omegaMinusTwo (k := 2) le_rfl
  have : (Nat.card ↥(omegaMinusTwo 2) : ℤ) = 25920 := by
    rw [h]
    decide
  exact_mod_cast this

end CFSG.CGT.Foote82.MC2
