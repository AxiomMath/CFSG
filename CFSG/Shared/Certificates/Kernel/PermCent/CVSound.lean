module

public import CFSG.Sporadic.Schreier.Enumeration
public import Certificates.Data.Kernel.PermCent.SmallB
import CFSG.Certificates.Kernel.PermCent.CVSound

namespace CFSG.Certificates.Kernel.PkCV.Sp6B
open CFSG.Sporadic.Schreier
open CFSG.GH74.KGroups

public theorem enum_ev (Q : RawSchreierDatum 36) : enumeration Q = (elemsC Q).map ev :=
  (elemsT_eq Q).symm.trans (elemsT_eq_elemsC Q)

end CFSG.Certificates.Kernel.PkCV.Sp6B
