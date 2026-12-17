module

public import CFSG.Sporadic.Co1.Module.OddChecks
public import CFSG.Sporadic.Co1.Module.LeechOddChecksInputs
public import CFSG.Sporadic.Co1.Module.LeechOddLitInputs
public import Certificates.Certificate10071
public meta import CFSG.Sporadic.Co1.Module.OddProg
public meta import CFSG.Sporadic.Co1.Module.OddChecks
public meta import CFSG.Sporadic.Co1.Module.OddNative
public meta import CFSG.Sporadic.Co1.Module.Forms
public meta import CFSG.Sporadic.Co1.Module.Orbits
public meta import Certificates.Data.CFSGNative.Co1.Data
public meta import Certificates.Data.CFSGNative.Co1.Odd

public section

namespace CFSG.Sporadic.Co1.Module.Odd

theorem zTwoLit_true : zTwoLitOK ∧ orbitYLitOK = true :=
  Certificates.certificate10071.2.2.2.1

end CFSG.Sporadic.Co1.Module.Odd
