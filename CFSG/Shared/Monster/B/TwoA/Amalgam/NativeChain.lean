module

public import CFSG.Monster.B.TwoA.Amalgam.OrderThreeCore
import CFSG.Monster.B.TwoA.Amalgam.NativeChain
import CFSG.Monster.B.TwoA.Fischer.AmbientRootNative

namespace CFSG.Monster.Existence
open CFSG.Monster
open CFSG.Monster.B
open CFSG.Monster.B.TwoA
open CFSG.Monster.B.TwoA.Amalgam

public theorem clabelS_injective :
    Function.Injective clabelS := fun _ _ h =>
  (global_label_of_ambient ambientRootOrbitsHyp).1 (congrArg Subtype.val h)

end CFSG.Monster.Existence
