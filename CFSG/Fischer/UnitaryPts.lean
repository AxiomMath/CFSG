module

public import CFSG.Fischer.UnitaryAction
public meta import Certificates.Data.CFSGNative.F4.Unitary
public import Mathlib
import Certificates.Kernel.Misc.Unitary

public section

namespace CFSG.Fischer

open CFSG.F4.Native

theorem ptsFacts : PtsFacts := ptsFacts_of KD.Misc.Unitary.uPtsOK_true

end CFSG.Fischer
