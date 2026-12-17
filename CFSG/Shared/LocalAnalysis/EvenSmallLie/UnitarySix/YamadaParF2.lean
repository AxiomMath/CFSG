module

public import CFSG.LocalAnalysis.EvenSmallLie.UnitarySix.YamadaParF2
import Mathlib.Data.Nat.Bitwise

namespace CFSG.EvenSmallLie.UnitarySix.YamadaPar

public theorem eq_zero_of_toVec_eq_zero {n v : ℕ} (hv : v < 2 ^ n) (h : toVec n v = 0) : v = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.zero_testBit]
  by_cases hi : i < n
  · have := congrFun h ⟨i, hi⟩
    simp only [toVec, Pi.zero_apply] at this
    cases hb : v.testBit i
    · rfl
    · rw [hb] at this; exact absurd this (by decide)
  · exact Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hv (Nat.pow_le_pow_right (by norm_num)
      (not_lt.mp hi)))

end CFSG.EvenSmallLie.UnitarySix.YamadaPar
