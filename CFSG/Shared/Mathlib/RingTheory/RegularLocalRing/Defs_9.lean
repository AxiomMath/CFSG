module

public import Mathlib.LinearAlgebra.Semisimple
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal

namespace CFSG.GroupTheory.HallHigmanB
open Module
open Polynomial
variable {K : Type*} {V : Type*} [Field K] [AddCommGroup V] [Module K V] {p : ℕ} [Fact p.Prime] [CharP K p]

public theorem isSemisimple_of_pow_eq_one {a : Module.End K V} {N : ℕ} (hN : a ^ N = 1)
    (hNp : (N : K) ≠ 0) : a.IsSemisimple := by
  refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero (p := X ^ N - C 1) ?_ ?_
  · exact (separable_X_pow_sub_C 1 hNp one_ne_zero).squarefree
  · simp [hN]

end CFSG.GroupTheory.HallHigmanB
