module

public import CFSG.LocalAnalysis.OddStandard.SmallF3.Omega.Sec10Defs
public import CFSG.LocalAnalysis.OddStandard.SmallF3.Omega.Sec10KS2a

namespace CFSG.OddStandard.SmallF3.Omega
open Subgroup
variable {G : Type} [Group G]

public theorem sec10L104_symm_mem_twoCoreIn {X : Subgroup G} (e : ↥X ≃* SL23) {y : SL23}
    (hy : y ^ 4 = 1) : ((e.symm y : ↥X) : G) ∈ twoCoreIn X := by
  refine mem_twoCoreIn_of_mem_pCore (mem_pCore_of_map_mem_pCore e ?_)
  rw [e.apply_symm_apply, sl23_pCore_eq_Q8, mem_sl23Q8]
  exact hy

end CFSG.OddStandard.SmallF3.Omega
