module

public import Init.Data.Nat.Lemmas
import CFSG.Certificates.Kernel.KStep.Laws
import CFSG.Certificates.Kernel.KStep.Native
import CFSG.Certificates.Kernel.Trace6091.TwinEq
import CFSG.Mathlib.Algebra.Group.Nat.Defs
import CFSG.Mathlib.Data.Bool.Basic
import CFSG.Mathlib.Data.Nat.Init
import CFSG.Monster.B.Rep4371.GlueDefs

namespace CFSG.KC.KStep.MonoAux

public theorem testBit_orLoop' (g : ℕ → ℕ) (t : ℕ) : ∀ n,
    (Nat.rec (motive := fun _ => ℕ) 0 (fun k acc => Nat.lor acc (g k)) n).testBit t =
      decide (∃ k < n, (g k).testBit t = true) := by
  intro n
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  exact Trace6091.testBit_orLoop g t n

end CFSG.KC.KStep.MonoAux
