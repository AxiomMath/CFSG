module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Ring.Aut
public import Mathlib.Basic.Finite.Defs
import Mathlib.Basic.Finite.Prod

namespace CFSG.Quasithin.Vol2.Ch10Reselect

public theorem finite_ringAut (K : Type*) [Field K] [Finite K] : Finite (RingAut K) :=
  Finite.of_injective (fun _σ : RingAut K => (_σ : K → K))
    (fun _σ _τ h => RingEquiv.ext (fun x => congrFun h x))

end CFSG.Quasithin.Vol2.Ch10Reselect
