module

public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Algebra.Torsor.Defs
import Mathlib.Computability.Reduce
import Mathlib.Data.ZMod.Units
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Normal.Defs
import Mathlib.GroupTheory.IsSubnormal
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.Perm.Centralizer
import Mathlib.GroupTheory.Transfer
import Mathlib.Order.CompletePartialOrder
import Mathlib.RingTheory.UniqueFactorizationDomain.Finsupp
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Topology.Closure

namespace CFSG
open scoped Pointwise
variable {G : Type} [Group G] [Finite G] {z : G} (hz : orderOf z = 2) {V : Type} [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]

omit [Finite G] [FiniteDimensional (ZMod 2) V] in
include hz in
public theorem z_inv_eq : z⁻¹ = z := by
  have h := pow_orderOf_eq_one z
  rw [hz, sq] at h
  exact inv_eq_of_mul_eq_one_right h

end CFSG
