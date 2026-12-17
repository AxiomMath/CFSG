module

public import CFSG.Certificates.Kernel.BfsPinAlg
public import Certificates.Data.Kernel.HexaK

namespace CFSG.KC.HeGlueK
open CFSG.KC.BfsPin
open CFSG.KC.HexaK
variable {n : Nat} {w : Nat}

public theorem _root_.CFSG.KC.BfsPin.PP.mulK {a b : Nat} (ha : PP n w a) (hb : PP n w b) :
    PP n w (mul n w a b) := ha.mul hb

end CFSG.KC.HeGlueK
