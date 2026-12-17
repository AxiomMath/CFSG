module

public import CFSG.Blueprint.NativeSporadic
public import Certificates.Data.CFSGNative.Th.Core

namespace CFSG.Sporadic.J3

public theorem wsChar_eq_asciiWhitespace :
    Th.Native.wsChar = CFSG.Blueprint.NativeSporadic.asciiWhitespace := by
  funext c; unfold Th.Native.wsChar; rfl

end CFSG.Sporadic.J3
