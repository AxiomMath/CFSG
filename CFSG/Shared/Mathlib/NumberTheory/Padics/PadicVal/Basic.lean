module

public import Mathlib.Algebra.Ring.Parity
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Computability.Reduce
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Group

namespace CFSG

public theorem odd_pow_sub_one_two_pow {n j : ℕ} (hn : 1 ≤ n) (hj : 1 ≤ j) : Odd ((2 ^ n) ^ j - 1) := by
  rw [← pow_mul]
  exact Nat.Even.sub_odd Nat.one_le_two_pow
    (Nat.even_pow.mpr ⟨even_two, by positivity⟩) odd_one

end CFSG
