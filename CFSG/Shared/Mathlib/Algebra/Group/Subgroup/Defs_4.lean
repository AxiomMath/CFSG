module

public import Mathlib.Algebra.Group.Subgroup.Defs

namespace CFSG.Quasithin.F112Crit.ConjAut
variable {G : Type*} [Group G] (V : Subgroup G)

public theorem _root_.CFSG.UnitaryInvolutionIndex.conj_mem_of_mem_normalizer {g : G} (hg : g ∈ Subgroup.normalizer (V : Set G)) {v : G} (hv : v ∈ V) :
    g * v * g⁻¹ ∈ V :=
  (Subgroup.mem_normalizer_iff.mp hg v).mp hv

end CFSG.Quasithin.F112Crit.ConjAut
