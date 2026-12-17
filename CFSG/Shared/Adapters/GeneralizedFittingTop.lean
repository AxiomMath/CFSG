module

public import CFSG.Quasithin.Background.B6Defs
import CFSG.Adapters.GeneralizedFittingTop
import CFSG.ThirdParty.QiuzhenCFSG.GorensteinWalter.Section2.ControlCore

namespace CFSG.AGLEmbeddingD2.Tits.GN516
open CFSG.Open
open CFSG.Quasithin
variable {Y : Type*} [Group Y]

public theorem isComponentOf_conjSub {L : Subgroup Y} (hL : Open.IsComponentOf L ⊤) (t : Y) :
    Open.IsComponentOf (B6.conjSub t L) ⊤ :=
  (CFSG.Adapters.isComponentOf_top_iff _).2
    (GorensteinWalter.isComponentOf_conjugateSubgroup_of_mem
      ((CFSG.Adapters.isComponentOf_top_iff L).1 hL) t (Subgroup.mem_top t))

end CFSG.AGLEmbeddingD2.Tits.GN516
