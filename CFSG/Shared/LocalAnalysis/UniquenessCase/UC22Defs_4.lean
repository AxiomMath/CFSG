module

public import CFSG.LocalAnalysis.UniquenessCase.UC22Defs
import CFSG.LieType.Simplicity.Classical

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Open
open CFSG.LocalAnalysis.UniquenessCase.UC22
open scoped Matrix commutatorElement

public theorem s168e3_isSimpleGroup_of_isL3 {X : Type} [Group X] (h : IsL3 X 1) :
    IsSimpleGroup X :=
  (CFSG.LieType.Simplicity.fam_PSL_simplicity X 3 2 1
    (CFSG.Blueprint.LieModel.statedClassicalModel h (by decide))).2

end CFSG.LocalAnalysis.UniquenessCase.PartTwo
