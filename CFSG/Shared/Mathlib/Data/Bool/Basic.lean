module

public import CFSG.Quasithin.Background.F918U0
import CFSG.Mathlib.Data.Bool.Basic

namespace CFSG.Quasithin.D35Chk

public theorem testBit_bit (a k i : ℕ) : (bit a k).testBit i = (decide (i = 0) && a.testBit k) := by
  simp only [bit, Nat.land_eq, Nat.shiftRight_eq', Nat.testBit_and, Nat.testBit_shiftRight, testBit_one']
  by_cases h : i = 0
  · subst h; simp
  · simp [h]

end CFSG.Quasithin.D35Chk
