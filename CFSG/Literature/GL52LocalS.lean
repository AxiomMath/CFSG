module

public import CFSG.Adapters.ProjectiveSpecialLinear
public import CFSG.Literature.GL52Basic
public import CFSG.Sporadic.Schreier.Enumeration
public import Certificates.Data.CFSGNative.SporadicSchreier.Count

public section

namespace CFSG.Literature.GL52

open CFSG CFSG.Sporadic.Th CFSG.Sporadic.Th.Native CFSG.Sporadic.Schreier
  CFSG.Sporadic.Schreier.Native

theorem orderOf_conj (g x : G) : orderOf (g * x * g⁻¹) = orderOf x :=
  MulEquiv.orderOf_eq (MulAut.conj g) x

end CFSG.Literature.GL52
