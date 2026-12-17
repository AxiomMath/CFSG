module

public import CFSG.LocalAnalysis.EvenSmallLie.OmegaEight.NativeModelBase
public import CFSG.RankThree.PartTwo.Sec4.T444.Item434O8pE9Data
import CFSG.LocalAnalysis.EvenSmallLie.OmegaEight.NativeModel
import CFSG.RankThree.PartTwo.Sec4.T444.Item434AltPerm

namespace CFSG.AGLEmbedding.O8pCent
open CFSG.EvenSmallLie.OmegaEight
open CFSG.RankThree.PartTwo.Sec4.Item434O8pE9

public theorem o8pE9_qOrd :
    o8pE9.qOrd = 3 ^ (Nat.card omegaT).factorization 3 := by
  have h : o8pE9.qOrd = 3 ^ 5 := by simp [o8pE9]
  rw [h, card_omegaT, show (174182400 : ℕ) = 3 ^ 5 * 716800 by norm_num,
    CFSG.RankThree.PartTwo.Sec4.Item434AltPerm.factorization_three_pow_mul 5 (by norm_num)]

end CFSG.AGLEmbedding.O8pCent
