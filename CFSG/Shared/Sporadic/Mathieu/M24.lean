module

public import CFSG.Blueprint.NativeSporadic
import CFSG.Sporadic.Mathieu.M24
import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.GroupAction.Lemmas

namespace CFSG.RankThree.PartTwo.Sec21.Item21Early2Proof
open CFSG
open CFSG.Blueprint

public theorem center_nativeM24_eq_bot :
    Subgroup.center NativeSporadic.M24 = ⊥ := by
  have : IsSimpleGroup NativeSporadic.M24 := CFSG.Sporadic.Mathieu.fam_m24_simplicity.2.2
  refine EvenSporadicStandard.HSStd.Zassenhaus.ONan.center_eq_bot_of_isSimpleGroup_of_not_prime_card ?_
  rw [CFSG.Sporadic.Mathieu.card_M24]
  norm_num

end CFSG.RankThree.PartTwo.Sec21.Item21Early2Proof

namespace CFSG.QuasithinUnique.Ch1.SporLat.M24
open CFSG.Sporadic.Mathieu (m24a m24b card_M24 m24_hyp)

public theorem m24_card : Nat.card ↥CFSG.Blueprint.NativeSporadic.M24 = 2 ^ 10 * 239085 := by
  rw [card_M24]; norm_num

end CFSG.QuasithinUnique.Ch1.SporLat.M24
