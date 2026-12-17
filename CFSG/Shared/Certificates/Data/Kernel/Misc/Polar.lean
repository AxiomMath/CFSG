module

public import Certificates.Data.CFSGNative.F4.Basic
public import Certificates.Data.Kernel.Misc.Polar

namespace CFSG.KD.Misc.Polar
open CFSG.KC.Misc
open CFSG.KC.Misc.Polar
open CFSG.F4.Native
set_option maxRecDepth 200000

public theorem hermR_eq (c d : Nat) : hermR c d = hermC c d := rfl

end CFSG.KD.Misc.Polar
