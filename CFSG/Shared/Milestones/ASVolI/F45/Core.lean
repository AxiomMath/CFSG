module

public import CFSG.Milestones.ASVolI.F45.Core
import CFSG.Milestones.ASVolI.F45.L3
import CFSG.Milestones.ASVolI.F45.Sp4
import CFSG.Milestones.ASVolI.F45.U

namespace CFSG.ASVolI

public theorem burnsideF46_lieFactsAll : burnsideF45_LieFactsAll :=
  burnsideF45_lieFactsAll_of_classical
    (fun _ _ _ _ _ _ _ hyp hp => burnsideF45_facts45L_L3 hyp hp _)
    (fun _ _ _ _ _ _ _ hyp hp => burnsideF45_facts45L_Sp4 hyp hp _)
    (fun _ _ _ _ _ _ _ hyp hp => burnsideF45_facts45L_U4 hyp hp _)
    (fun _ _ _ _ _ _ _ hyp hp => burnsideF45_facts45L_U5 hyp hp _)

end CFSG.ASVolI
