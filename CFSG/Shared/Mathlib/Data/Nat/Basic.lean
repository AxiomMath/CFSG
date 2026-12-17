module

public import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Data.Nat.Basic

namespace CFSG.KS.CB

public theorem set_getC {a : Array Nat} {i j : Nat} {v : Nat} (hi : i < a.size) :
    (a.set! i v)[j]! = if j = i then v else a[j]! := by
  by_cases hj : j < a.size
  · have hj' : j < (a.set! i v).size := by simpa using hj
    rw [getElem!_pos _ j hj', getElem!_pos a j hj]
    simp only [Array.set!_eq_setIfInBounds]
    rw [Array.getElem_setIfInBounds]
    by_cases hij : j = i
    · subst hij
      simp
    · rw [ite_eq_right (Ne.symm hij), ite_eq_right hij]
  · have hj' : ¬ j < (a.set! i v).size := by simpa using hj
    have hij : j ≠ i := by omega
    rw [getElem!_neg _ j hj', getElem!_neg a j hj, ite_eq_right hij]

end CFSG.KS.CB

namespace CFSG.KC.Misc.Oq

public theorem two_pow_lt {i : ℕ} (hi : i < 6) : 2 ^ i < 64 :=
  lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide) hi) (by decide)

end CFSG.KC.Misc.Oq
