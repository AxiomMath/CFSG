module

public import CFSG.LocalAnalysis.SectionRank.NativeKGroup
import CFSG.Foundations.KCoreClosure

namespace CFSG.Quasithin.E2

public theorem isKGroupCat_of_solvable {Y : Type} [Group Y] [Finite Y] (hY : Group.IsSolvable Y) :
    CFSG.SectionRank.IsKGroupCat Y :=
  CFSG.KCore.KGroupAllSimple.of_isSolvable CFSG.SectionRank.catalog_containsAbelianSimple hY

end CFSG.Quasithin.E2
