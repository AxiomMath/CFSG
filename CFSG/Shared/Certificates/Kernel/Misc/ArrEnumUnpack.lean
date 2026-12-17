module

public import Certificates.Kernel.NT44.Pack2
import CFSG.Certificates.Kernel.Enum.ZCSound
import CFSG.Certificates.Kernel.LocalQTCovTPrim
import CFSG.Certificates.Kernel.Misc.ArrBind
import CFSG.Certificates.Kernel.Misc.ArrEnumUnpack
import CFSG.Certificates.Kernel.Misc.ConjTree
import CFSG.Certificates.Kernel.Misc.PermClosSound
import CFSG.Certificates.Kernel.Misc.RowsBind
import CFSG.Certificates.Kernel.Spor.RawSiftK
import CFSG.Init.Data.Array.Basic
import Certificates.Kernel.NT44.BindEq
import Certificates.Kernel.NT44.BindTr
import Certificates.Kernel.NT44.Inv

namespace CertificateChecks.KernelNT44.CommGlue
open CFSG.GH74.GLS.NT44.PermutationNative
open CFSG.KS.Raw (unpack)
open CFSG.KC.Misc.ArrEnum (allNP_iff rowsBind_arr)
open CertificateChecks.KernelNT44
set_option maxRecDepth 400000
set_option quotPrecheck false

public theorem tr_eq : tr () = ((List.range 256).map fun i => unpack 4 8 (nt44Tr i)).toArray :=
  rowsBind_arr tr_size nt44_tr_bind

end CertificateChecks.KernelNT44.CommGlue
