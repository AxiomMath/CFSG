module

public import CFSG.ClassicalInvolution.Q3.ONanTA3SmallCheck
public import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Basic

namespace CFSG.Certificates.Kernel.ONanSmall
open CFSG.ClassicalInvolution.Q3.TA3.Check
variable {M : Type*} {N : Type*} [Group M] [DecidableEq M] [Group N] [DecidableEq N] (f : M →* N) (hf : Function.Injective f)

omit [DecidableEq M] [DecidableEq N] hf in
public theorem q8B_map (t a b : M) : q8B (f t) (f a) (f b) = (q8B t a b).map f := by
  simp [q8B, map_mul]

end CFSG.Certificates.Kernel.ONanSmall
