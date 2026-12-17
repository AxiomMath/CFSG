module

public import CFSG.LieType.Simplicity.Classical
public import CFSG.Blueprint.Catalog

public section

namespace CFSG.Open.StatedAPI

open CFSG.Assembly.LowTwoRank

end CFSG.Open.StatedAPI

namespace CFSG.Blueprint

open CFSG.Assembly.LowTwoRank

theorem LieModel.isSimpleGroup_of_mem_classicalTags {X : Type} [Group X] {t : StatedLieTag}
    {n p f : ℕ} (ht : t ∈ classicalTags) (h : LieModel X t n p f) : IsSimpleGroup X :=
  OddStandard.SmallF3.Omega.ffOutFFRankAutMain_isSimple (h.statedClassicalModel ht)

end CFSG.Blueprint
