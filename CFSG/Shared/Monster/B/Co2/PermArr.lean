module

public import Certificates.Data.Fi24Rank.Common
import CFSG.Monster.B.Co2.PermArr

namespace CFSG.KC.Fi22RkS
open CFSG.Monster.B.Co2
open CFSG.Monster.B.Co2.Native
open CFSG.LocalAnalysis.GLTheoremA.H1017.Fi24RankNative

public theorem anyLt_iff' {N : Nat} {p : Nat → Bool} : anyLt N p = true ↔ ∃ i < N, p i = true := by
  unfold anyLt
  rw [Bool.not_eq_true', ← Bool.not_eq_true, allLt_iff]
  simp

end CFSG.KC.Fi22RkS
