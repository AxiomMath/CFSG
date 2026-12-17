module

public import Certificates.Data.Kernel.Misc.T46
public import CFSG.Certificates.Kernel.Misc.T46Defs
import CFSG.Certificates.Kernel.Spor.PK.T46
public import CFSG.Certificates.Kernel.Misc.O73Defs

public section

namespace CFSG.KC.Misc.T46

open CFSG.F4.Native CFSG.Sporadic.Th.Native CFSG.Perm.Native CFSG.Sporadic.Fi22.Native

theorem t46_eq : t46SimpleCertificate () =
    t46G uPts wordStrings t46TvWords [30, 33, 16, 12, 9, 39, 39] [41, 46, 21, 23, 36] t46Base
      t46SubRoot := rfl

end CFSG.KC.Misc.T46

end
