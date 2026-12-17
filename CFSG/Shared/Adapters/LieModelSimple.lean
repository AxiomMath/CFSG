module

public import CFSG.Blueprint.Catalog
import CFSG.Adapters.LieModelSimple

namespace CFSG.ComponentClassification.GSThmB.Seven

public theorem isSimpleGroup_of_lieModel_psp {Y : Type} [Group Y] {n p f : ℕ}
    (h : Blueprint.LieModel Y .PSp n p f) : IsSimpleGroup Y :=
  CFSG.Blueprint.LieModel.isSimpleGroup_of_mem_classicalTags (by decide) h

end CFSG.ComponentClassification.GSThmB.Seven

namespace CFSG.EvenSmallLie.UnitarySix.YamadaEnd
open CFSG.Blueprint
open scoped Pointwise MatrixGroups

public theorem isSimpleGroup_of_lieModel_PSU_four {Q : Type} [Group Q] (hQ : LieModel Q .PSU 4 2 1) :
    IsSimpleGroup Q :=
  CFSG.Blueprint.LieModel.isSimpleGroup_of_mem_classicalTags (by decide) hQ

end CFSG.EvenSmallLie.UnitarySix.YamadaEnd
