module

public import CFSG.Blueprint.NativeSporadic
import CFSG.LocalAnalysis.Replacement.ClassTwo
import CFSG.Sporadic.HS

namespace CFSG.RankThree.PartTwo.Sec21.Hering214
open CFSG.Blueprint

public theorem hs_center_eq_bot :
    Subgroup.center NativeSporadic.HS = ⊥ := by
  have : Finite NativeSporadic.HS := CFSG.Sporadic.HS.fam_hs_simplicity.1
  refine center_eq_bot_of_simple_of_not_prime CFSG.Sporadic.HS.isSimpleGroup_HS ?_
  rw [CFSG.Sporadic.HS.card_HS]
  norm_num

end CFSG.RankThree.PartTwo.Sec21.Hering214
