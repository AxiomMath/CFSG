module

public import Certificates.Data.Kernel.SmithEKS
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.NeZero
import Mathlib.Data.LawfulXor.Basic

namespace CFSG.SmithE.K

public theorem applyL_zero (S : List Nat) : applyL S 0 = 0 := by
  induction S with
  | nil => rfl
  | cons x S ih =>
    have e : applyL (x :: S) 0 = (if (0 : Nat).testBit 0 then x else 0) ^^^ applyL S (0 / 2) := rfl
    rw [e, Nat.zero_div, ih]
    simp

end CFSG.SmithE.K
