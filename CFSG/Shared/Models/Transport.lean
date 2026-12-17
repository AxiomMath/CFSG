module

public import CFSG.Models
import CFSG.Models.Transport

namespace CFSG.RankThree.PartTwo.KFacts.KS21Mult
open CFSG
open CFSG.Assembly.LowTwoRank
open CFSG.Models
open Matrix

public theorem lieModel_of_mulEquiv {X Y : Type} [Group X] [Group Y] (e : X ≃* Y) {t : StatedLieTag}
    {n p f : ℕ} (h : LieModel Y t n p f) : LieModel X t n p f :=
  CFSG.Models.LieModel.of_mulEquiv e.symm h

end CFSG.RankThree.PartTwo.KFacts.KS21Mult
