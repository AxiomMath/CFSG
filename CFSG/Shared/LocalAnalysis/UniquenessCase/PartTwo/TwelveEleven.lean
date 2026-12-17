module

public import CFSG.LocalAnalysis.UniquenessCase.UC22Defs
import CFSG.LocalAnalysis.UniquenessCase.PartTwo.TwelveEleven
import CFSG.LocalAnalysis.UniquenessCase.UC22P22f

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Open
open Subgroup
open CFSG.LocalAnalysis.UniquenessCase.UC22
variable {G : Type} [Group G] [Finite G]

public theorem c23_fstar_centralizer (D : Data G) {z : G} (hz1 : z ≠ 1) (hz2 : z ^ 2 = 1) :
    Fstar (centralizer ({z} : Set G)) = pCoreOf 2 (centralizer ({z} : Set G)) :=
  TwelveEleven.fstar_eq_pCoreOf_of_charTwo
    (D.standing.charTwo _ (uc22p22f_isTwoLocal_centralizer hz1 hz2))

end CFSG.LocalAnalysis.UniquenessCase.PartTwo
