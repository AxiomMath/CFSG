module

public import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Computability.Reduce
import Mathlib.Data.Nat.Bitwise
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.NormNum.Prime

namespace CFSG

public theorem l154_dvd_sq_sub_one (q : ℕ) (hq : 1 ≤ q) : q + 1 ∣ q ^ 2 - 1 :=
  ⟨q - 1, by
    have h1 : 1 ≤ q ^ 2 := Nat.one_le_pow _ _ hq
    zify [h1, hq]
    ring⟩

end CFSG
