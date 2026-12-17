module

public import Certificates.Data.GMS78RuSModelData
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Tactic.NormNum.Ineq

namespace CFSG.ComponentClassification.GMS78.RuSModel
open CFSG.GMS78RuS

public theorem dPartN_fst_lt (d : Fin 8) (c n : ℕ) : (dPartN d c n).1 < 256 := by
  induction n with
  | zero => simp [dPartN]
  | succ n ih =>
    simp only [dPartN]
    split_ifs
    · exact Nat.xor_lt_two_pow (by simpa using ih)
        (Nat.pow_lt_pow_right (by norm_num) (dMul d (fin8Of n)).isLt)
    · exact ih

end CFSG.ComponentClassification.GMS78.RuSModel
