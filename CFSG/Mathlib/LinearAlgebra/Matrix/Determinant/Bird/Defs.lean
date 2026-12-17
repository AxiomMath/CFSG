module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Ring.Int.Defs
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Supplementary lemmas for `Mathlib.LinearAlgebra.Matrix.Determinant.Bird.Defs`

Lemmas about notions from `Mathlib.LinearAlgebra.Matrix.Determinant.Bird.Defs` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem odd_prod_pow_add_one {q : ℕ} (hq : Even q) (n : ℕ) :
    Odd (∏ i ∈ Finset.Icc 1 n, (q ^ i + 1)) :=
  Finset.prod_induction _ Odd (fun _ _ ha hb => ha.mul hb) odd_one fun i hi =>
    (hq.pow_of_ne_zero (by have := (Finset.mem_Icc.1 hi).1; omega)).add_one

theorem odd_prod_two_pow_sub_one (m : ℕ) :
    Odd (∏ i ∈ Finset.Icc 1 m, ((2 : ℤ) ^ (2 * i) - 1)) :=
  Finset.prod_induction _ Odd (fun _ _ ha hb => ha.mul hb) odd_one fun i hi =>
    (even_two.pow_of_ne_zero (by have := (Finset.mem_Icc.mp hi).1; omega)).sub_odd odd_one

end CFSG
