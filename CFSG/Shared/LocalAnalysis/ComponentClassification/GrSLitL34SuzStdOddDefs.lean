module

public import CFSG.LocalAnalysis.ComponentClassification.GrSLitL34SuzStdOddDefs
import CFSG.LocalAnalysis.ComponentClassification.StandardSubgroupAPI

namespace CFSG.ComponentClassification.GrSLit.L34Sec5S
open CFSG
open Subgroup
variable {G : Type} [Group G] [Finite G] {A : Subgroup G} {t : G}

public lemma l34SuzOdd_centralizer_le_normalizer (hS : L34SuzOddSetting A t) :
    centralizer ({t} : Set G) ≤ Subgroup.normalizer (A : Set G) :=
  fun _ hh => (CFSG.IsStandardSubgroup.standardComponentIsStandard hS.standard)
    |>.mem_normalizer_of_commute hS.t_mem hS.orderOf_t
      (Subgroup.mem_centralizer_singleton_iff.mp hh)

end CFSG.ComponentClassification.GrSLit.L34Sec5S
