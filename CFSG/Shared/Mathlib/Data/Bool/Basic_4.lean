module

public import CFSG.Quasithin.Background.F918W0
import CFSG.Mathlib.Data.Bool.Basic

namespace CFSG.Quasithin.D35ValChk

public theorem bit_eq_ite (a k : Nat) : bit a k = if a.testBit k then 1 else 0 := by
  simp only [bit, Nat.land_eq, Nat.shiftRight_eq', Nat.and_one_is_mod, testBit_eq_mod]
  rcases Nat.mod_two_eq_zero_or_one (a >>> k) with h | h <;> simp [h]

end CFSG.Quasithin.D35ValChk
