module

public import CFSG.LocalAnalysis.EvenSmallLie.OmegaEight.ChainInvData
import CFSG.Certificates.Kernel.O8OrthProved

namespace CFSG.EvenSmallLie.OmegaEight.Chain
open CFSG.EvenSmallLie.UnitarySix.YamadaPar

public theorem toVec_colsActAux (C : List ℕ) (z : ℕ) (n : ℕ) :
    toVec 6 (colsActAux C z n) =
      ∑ j ∈ Finset.range n, bz (z.testBit j) • toVec 6 (C.getD j 0) := by
  induction n with
  | zero =>
    ext i
    simp [colsActAux, toVec]
  | succ n ih =>
    rw [colsActAux, KC.O8.DickPf.dtoVec_xor, ih, Finset.sum_range_succ]
    congr 1
    by_cases h : z.testBit n
    · simp [h]
    · simp only [h, Bool.false_eq_true, ite_false, bz_false, zero_smul]
      ext i
      simp [toVec]

end CFSG.EvenSmallLie.OmegaEight.Chain
