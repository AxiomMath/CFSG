module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Ring.Equiv
public import Mathlib.Basic.Finite.Defs
import Mathlib.Basic.Finite.Prod

namespace CFSG.Fischer
variable {G : Type*} [Group G]

public theorem _root_.CFSG.finite_mulAut_82 [Finite G] : Finite (MulAut G) :=
  Finite.of_injective (fun f : MulAut G => (f : G → G)) fun _ _ h => MulEquiv.ext (congrFun h)

end CFSG.Fischer

namespace CFSG
variable {K : Type} [Field K] [Finite K]

public theorem finite_ringAut : Finite (K ≃+* K) :=
  Finite.of_injective (fun σ : K ≃+* K => (σ : K → K)) DFunLike.coe_injective

end CFSG

namespace CFSG
variable {V : Type} [CommGroup V]

public theorem instFiniteMulAut_cFSG [Finite V] : Finite (MulAut V) :=
  Finite.of_injective _ (DFunLike.coe_injective (F := MulAut V))

end CFSG
