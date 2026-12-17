module

public import Certificates.Data.H9Four
import Mathlib.Algebra.Field.ZMod

namespace CFSG.KC.H9Four.Masks
open CFSG.Quasithin.H13.H9Four

public theorem mul_self_pt (p : Pt) : p * p = 1 := by
  have h : ∀ c : ZMod 2, c + c = 0 := by decide
  refine Prod.ext ?_ ?_
  · change Multiplicative.ofAdd (Multiplicative.toAdd p.1 + Multiplicative.toAdd p.1) =
      Multiplicative.ofAdd 0
    congr 1
    funext i
    exact h _
  · change Multiplicative.ofAdd (Multiplicative.toAdd p.2 + Multiplicative.toAdd p.2) =
      Multiplicative.ofAdd 0
    congr 1
    funext i
    exact h _

end CFSG.KC.H9Four.Masks
