module

public import CFSG.Quasithin.Recognition.St84.Hyp
import CFSG.Quasithin.Recognition.St84.Basic

namespace CFSG.Quasithin.St84.Setup
open SimpleGraph
open scoped Pointwise commutatorElement
variable {V : Type} {G : Type} [Group G] [MulAction G V] {Γ : SimpleGraph V}

public theorem le_normalizer_Z_of_le_Gi (X : Setup Γ G) {H : Subgroup G} {i : ℤ}
    (h : H ≤ X.Gi i) : H ≤ Subgroup.normalizer (X.Z i : Set G) :=
  fun g hg => Subgroup.mem_normalizer_iff_map_conj_eq.mpr (X.Z_normal i g (h hg))

end CFSG.Quasithin.St84.Setup
