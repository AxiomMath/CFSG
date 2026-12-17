module

public import Mathlib.LinearAlgebra.Matrix.Rank
import CFSG.Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import CFSG.Mathlib.LinearAlgebra.Matrix.Rank

namespace CFSG.LocalAnalysis.WeakClosure81.TimTI

public theorem timti_rank_sub_one_eq_one {F : Type} [Field F] [CharP F 2]
    {ι : Type} [Fintype ι] [DecidableEq ι] (hcard : Fintype.card ι ≤ 3)
    {t : Matrix ι ι F} (ht : t * t = 1) (ht1 : t ≠ 1) : (t - 1).rank = 1 := by
  have hle := Matrix.rank_add_rank_le_card_of_mul_eq_zero
    (A := t - 1) (B := t - 1) (timti_sub_one_mul_self ht)
  have hpos : 0 < (t - 1).rank := by
    by_contra h0
    have h0' : (t - 1).rank = 0 := Nat.eq_zero_of_not_pos h0
    exact ht1 (sub_eq_zero.mp (timti_rank_eq_zero_imp h0'))
  omega

end CFSG.LocalAnalysis.WeakClosure81.TimTI
