module

public import Init.Data.Nat.Bitwise.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.Ring.RingNF

namespace CFSG.Certificates.TwDce.Words

public theorem shr4 (s : ℕ) : Nat.shiftRight s 4 = s / 16 := by
  rw [show Nat.shiftRight s 4 = s >>> 4 from rfl, Nat.shiftRight_eq_div_pow]

end CFSG.Certificates.TwDce.Words
