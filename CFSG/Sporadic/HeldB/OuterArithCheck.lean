module

public import CFSG.Sporadic.HeldB.AutData
public import Certificates.Data.CFSGNative.Schreier.Check
public meta import CFSG.Sporadic.HeldB.AutData
public meta import Certificates.Data.CFSGNative.Schreier.Check
public import CFSG.Sporadic.HeldB.OuterArithCheckInputs

public section

namespace CFSG.Sporadic.HeldB

open CFSG.Monster.B.Co2.Native CFSG.Certificates.Native

@[expose] def heUArr : Array ℕ := hePowA heAutRArr 5

end CFSG.Sporadic.HeldB
