module

public import CFSG.LieType.Chevalley.NativeHolds
import CFSG.LieType.Chevalley.RootConj
import CFSG.LieType.Chevalley.TwistUnipotent

namespace CFSG.LieType.Chevalley
open CFSG.Blueprint.Chevalley
variable {τ : Tag} {K : Type} [Field K]

public theorem xElement_injective (i : Fin τ.rank) : Function.Injective (xElement (K := K) i) := by
  intro a b h
  by_contra hab
  apply xElement_ne_one (K := K) (sub_ne_zero.2 hab) (j := i)
  rw [sub_eq_add_neg, xElement_add, ← xElement_inv, h, mul_inv_cancel]

end CFSG.LieType.Chevalley
