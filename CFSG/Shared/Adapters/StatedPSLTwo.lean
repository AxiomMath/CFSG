module

public import CFSG.Blueprint.Catalog
import CFSG.Adapters.StatedPSLTwo

namespace CFSG.Blueprint

public theorem LieModel.isSimpleGroup_psl_two {X : Type} [Group X] {p f : ℕ}
    (h : LieModel X .PSL 2 p f) : IsSimpleGroup X :=
  Open.StatedAPI.isSimpleGroup_of_statedClassicalModel_psl_two (h.statedClassicalModel (by decide))

end CFSG.Blueprint
