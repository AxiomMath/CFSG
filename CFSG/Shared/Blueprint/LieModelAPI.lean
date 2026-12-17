module

public import CFSG.Blueprint.Catalog
import CFSG.Blueprint.LieModelAPI

namespace CFSG.RankThree.GF2n
open CFSG
open CFSG.Blueprint

public theorem suzukiModel_of_lieModel {G : Type} [Group G] {p f : ℕ}
    (h : LieModel G .twistedB2 0 p f) : SuzukiModel G p f :=
  (CFSG.Blueprint.LieModel.suzukiModel h).2

end CFSG.RankThree.GF2n

namespace CFSG.RankThree.PartOne.K133

public theorem suzukiModel_of_lieModel {X : Type} [Group X] {f : ℕ}
    (h : CFSG.Blueprint.LieModel X .twistedB2 0 2 f) : CFSG.Blueprint.SuzukiModel X 2 f :=
  (CFSG.Blueprint.LieModel.suzukiModel h).2

end CFSG.RankThree.PartOne.K133
