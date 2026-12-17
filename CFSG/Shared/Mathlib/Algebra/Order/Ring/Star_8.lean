module

public import Certificates.Data.FzBU
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Tactic.NormNum.Ineq

namespace CFSG.OddStandard.SmallF3.FritzII
open Certificates.FzBU

public theorem f4mul_lt (a b : ℕ) : f4mul a b < 4 := by
  unfold f4mul
  have h1 : (a % 2 * (b % 2) + a / 2 * (b / 2)) % 2 < 2 := Nat.mod_lt _ (by norm_num)
  have h2 : (a % 2 * (b / 2) + a / 2 * (b % 2) + a / 2 * (b / 2)) % 2 < 2 :=
    Nat.mod_lt _ (by norm_num)
  omega

end CFSG.OddStandard.SmallF3.FritzII
