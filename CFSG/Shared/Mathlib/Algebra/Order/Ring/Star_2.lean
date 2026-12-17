module

public import Certificates.Data.FzR10A
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Tactic.NormNum.Ineq

namespace CFSG.OddStandard.SmallF3.FritzII
open Certificates.FzR10A

public lemma fzrAux_ap_hi (m : Mat) (n : ℕ) :
    m.ap n / 8 % 8 = (m.c * (n % 8) + m.d * (n / 8 % 8)) % 8 := by
  simp only [Mat.ap]
  rw [Nat.add_mul_div_left _ _ (by norm_num : 0 < 8)]
  have hA : (m.a * (n % 8) + m.b * (n / 8 % 8)) % 8 / 8 = 0 :=
    Nat.div_eq_of_lt (Nat.mod_lt _ (by norm_num))
  rw [hA, Nat.zero_add, Nat.mod_mod]

end CFSG.OddStandard.SmallF3.FritzII
