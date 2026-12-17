module

public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Basic.Finite.Defs
import Mathlib.Algebra.Group.Subgroup.Finite

namespace CFSG.QuasithinUnique.Out21
variable {G : Type} [Group G] [Finite G] {K : Subgroup G}

public theorem finite_mulAut (K : Subgroup G) : Finite (MulAut ↥K) :=
  Finite.of_injective (fun σ : MulAut ↥K => (σ : ↥K → ↥K)) DFunLike.coe_injective

end CFSG.QuasithinUnique.Out21
