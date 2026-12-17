module

public import CFSG.Certificates.Kernel.Enum.Defs
import CFSG.Certificates.Kernel.Spor.Loops
import Mathlib.Algebra.Order.Ring.Nat

namespace CFSG.KD.E27Orth
open CFSG.KC.Enum

public theorem all_of_blocks {f : ℕ → Bool} {c m : ℕ}
    (h : ∀ k < m, allN c (fun i => f (Nat.add (Nat.mul c k) i)) = true) :
    ∀ i < c * m, f i = true := by
  intro i hi
  have hc : 0 < c := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hi
  have := CFSG.KS.allN_spec (h (i / c) (Nat.div_lt_of_lt_mul hi)) (i % c) (Nat.mod_lt _ hc)
  rwa [Nat.add_eq, Nat.mul_eq, Nat.div_add_mod] at this

end CFSG.KD.E27Orth
