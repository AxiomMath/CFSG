module

public import CFSG.LocalAnalysis.OddStandard.SmallF3.Omega.Sec6Defs
import CFSG.LieType.Simplicity.Classical

namespace CFSG.OddStandard.SmallF3.Omega
open Subgroup
open CFSG.Blueprint
variable {G : Type} [Group G]

public theorem simple_oddCore_of_l281 [Finite G] {X : Subgroup G} (h : IsL281 X) :
    IsSimpleGroup (X ⧸ CFSG.oddCore X) := by
  unfold IsL281 at h
  exact (CFSG.LieType.Simplicity.fam_classical_converse (X ⧸ CFSG.oddCore X)
    ⟨.PSL, 2, 3, 4, h.statedClassicalModel_of_ne_zero (by norm_num)⟩).2.2

end CFSG.OddStandard.SmallF3.Omega
