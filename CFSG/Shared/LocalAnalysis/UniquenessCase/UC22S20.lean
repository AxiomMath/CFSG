module

public import CFSG.LocalAnalysis.UniquenessCase.UC22S20
import CFSG.Quasithin.Background.A3ComponentsAmbient

namespace CFSG.LocalAnalysis.UniquenessCase.UC22

public theorem Hinf_eq_perfectCore {G : Type} [Group G] (H : Subgroup G) :
    Hinf H = CFSG.Quasithin.perfectCore H :=
  (CFSG.Quasithin.perfectCore_eq_map_perfectResidual H).symm

end CFSG.LocalAnalysis.UniquenessCase.UC22
