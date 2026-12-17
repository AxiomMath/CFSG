module

public import CFSG.Quasithin.Vol2.Ch3Sec1Defs
import CFSG.Quasithin.Background.D2Misc

namespace CFSG.Quasithin
open CFSG.Open
variable {G : Type} [Group G] [Finite G]

public theorem qhatInt_le_qInt (M₀ V : Subgroup G) (hV : IsElemAbelian 2 V) :
    qhatInt M₀ V hV ≤ qInt M₀ V hV :=
  @qhatOf_le_qOf ↥V (commGroupOfElemAbelian hV) inferInstance (autOn M₀ V)

end CFSG.Quasithin
