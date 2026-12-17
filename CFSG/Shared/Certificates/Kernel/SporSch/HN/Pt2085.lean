module

public import CFSG.Sporadic.HNSchreier.FALocal
import Certificates.Kernel.SporSch.HN.Pt2085

namespace CertificateChecks.KernelSporSch.HNPt2085
open CFSG.KC.LL
open CFSG.KD.HNPt2085
open CFSG.Sporadic.HNSchreier
open CFSG.Sporadic.HNSchreier.Native
open CertificateChecks.KernelSporSch
open Matrix
set_option maxRecDepth 100000

public theorem fJ_comm_g5 : fJ * g5J = g5J * fJ :=
  HNPt2109.comm_of F_mat G5_mat cm_F.2.2.2.2.2

end CertificateChecks.KernelSporSch.HNPt2085
