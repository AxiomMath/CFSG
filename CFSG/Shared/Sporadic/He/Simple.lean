module

public import CFSG.Blueprint.NativeSporadic
import CFSG.Sporadic.He.Simple
import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.GroupAction.Lemmas

namespace CFSG.RankThree.PartTwo.Sec4.Proof430
open CFSG
open CFSG.Blueprint

public theorem center_He_eq_bot :
    Subgroup.center NativeSporadic.He = ⊥ := by
  have : IsSimpleGroup NativeSporadic.He := CFSG.Sporadic.He.isSimpleGroup_He
  refine EvenSporadicStandard.HSStd.Zassenhaus.ONan.center_eq_bot_of_isSimpleGroup_of_not_prime_card ?_
  rw [CFSG.Sporadic.He.card_He]
  norm_num

end CFSG.RankThree.PartTwo.Sec4.Proof430
