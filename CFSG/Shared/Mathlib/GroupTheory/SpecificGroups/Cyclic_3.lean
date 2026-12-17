module

public import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Order.CompletePartialOrder

namespace CFSG
open Equiv
open Equiv.Perm
variable {Ω : Type} [Fintype Ω] [DecidableEq Ω]

omit [Fintype Ω] [DecidableEq Ω] in
public theorem sylApplyInv (f : Perm Ω) (x : Ω) : f (f⁻¹ x) = x := f.apply_symm_apply x

end CFSG
