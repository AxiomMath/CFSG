module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Module.Defs
import CFSG.Mathlib.Data.Nat.Factorial.NatCast

namespace CFSG.Quasithin.InvolMat

public theorem neg_eq_self (K : Type*) {V : Type*} [Field K] [CharP K 2] [AddCommGroup V]
    [Module K V] (v : V) : -v = v :=
  neg_eq_of_add_eq_zero_right (add_self_eq_zero_of_charTwo K v)

end CFSG.Quasithin.InvolMat

namespace CFSG.SeitzReduction.OrthogonalLagrangian
variable {K : Type*} {V : Type*} [Field K] [AddCommGroup V] [Module K V]

variable (K) in
public theorem vec_sub_eq_add [CharP K 2] (x y : V) : x - y = x + y := by
  rw [sub_eq_add_neg, neg_eq_of_add_eq_zero_left (omegaInv_add_self K y)]

end CFSG.SeitzReduction.OrthogonalLagrangian
