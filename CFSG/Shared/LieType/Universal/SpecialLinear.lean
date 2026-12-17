module

public import CFSG.Foundations.Basic
public import CFSG.Open.StatedDefs
import CFSG.LieType.Universal.SpecialLinear

namespace CFSG.Open.StatedAPI
open CFSG.Assembly.LowTwoRank

public theorem isQuasisimple_statedSL_of_two_le {m : ℕ} (hm : 2 ≤ m) (K : Type) [Field K] :
    CFSG.IsQuasisimple ↥(StatedSL (m + 1) K) :=
  CFSG.LocalCores.isQuasisimple_of_mulEquiv (specialLinearGroupEquivStatedSL (m + 1) K)
    (CFSG.LieType.Universal.SpecialLinear.isQuasisimple m K hm)

end CFSG.Open.StatedAPI
