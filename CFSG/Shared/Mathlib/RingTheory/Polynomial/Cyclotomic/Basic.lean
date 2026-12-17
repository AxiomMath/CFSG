module

public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import CFSG.Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.Algebra.Order.Ring.Star

namespace CFSG.LieType.SeitzGeneration
open Polynomial

public theorem cyclotomic_six_eq : cyclotomic 6 ℤ = X ^ 2 - X + 1 := by
  refine cyc_of_mul (by norm_num) ?_
  rw [show Nat.properDivisors 6 = {1, 2, 3} by decide, Finset.prod_insert (by decide),
    Finset.prod_pair (by decide), cyclotomic_one, cyclotomic_two, cyclotomic_three_eq]
  ring

end CFSG.LieType.SeitzGeneration

namespace CFSG.LieType.SeitzGeneration
open Polynomial

public theorem cyclotomic_fourteen_eq :
    cyclotomic 14 ℤ = X ^ 6 - X ^ 5 + X ^ 4 - X ^ 3 + X ^ 2 - X + 1 := by
  refine cyc_of_mul (by norm_num) ?_
  rw [show Nat.properDivisors 14 = {1, 2, 7} by decide, Finset.prod_insert (by decide),
    Finset.prod_pair (by decide), cyclotomic_one, cyclotomic_two, cyclotomic_seven_eq]
  ring

end CFSG.LieType.SeitzGeneration

namespace CFSG.LieType.SeitzGeneration
open Polynomial

public theorem cyclotomic_four_eq : cyclotomic 4 ℤ = X ^ 2 + 1 := by
  refine cyc_of_mul (by norm_num) ?_
  rw [show Nat.properDivisors 4 = {1, 2} by decide, Finset.prod_pair (by decide),
    cyclotomic_one, cyclotomic_two]
  ring

end CFSG.LieType.SeitzGeneration

namespace CFSG.LieType.SeitzGeneration
open Polynomial

public theorem cyclotomic_fifteen_eq :
    cyclotomic 15 ℤ = X ^ 8 - X ^ 7 + X ^ 5 - X ^ 4 + X ^ 3 - X + 1 := by
  refine cyc_of_mul (by norm_num) ?_
  rw [show Nat.properDivisors 15 = {1, 3, 5} by decide, Finset.prod_insert (by decide),
    Finset.prod_pair (by decide), cyclotomic_one, cyclotomic_three_eq, cyclotomic_five_eq]
  ring

end CFSG.LieType.SeitzGeneration

namespace CFSG.LieType.SeitzGeneration
open Polynomial

public theorem cyclotomic_ten_eq : cyclotomic 10 ℤ = X ^ 4 - X ^ 3 + X ^ 2 - X + 1 := by
  refine cyc_of_mul (by norm_num) ?_
  rw [show Nat.properDivisors 10 = {1, 2, 5} by decide, Finset.prod_insert (by decide),
    Finset.prod_pair (by decide), cyclotomic_one, cyclotomic_two, cyclotomic_five_eq]
  ring

end CFSG.LieType.SeitzGeneration
