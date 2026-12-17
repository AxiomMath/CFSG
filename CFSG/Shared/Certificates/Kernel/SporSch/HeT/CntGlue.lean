module

public import CFSG.Sporadic.HeldB.CertPChainData
import Certificates.Kernel.SporSch.HeT.CntGlue
import Certificates.Kernel.SporSch.PairHe.Check2223

namespace CertificateChecks.KernelSporSch.HeF15
open CFSG.KC.Enum
open CFSG.KS
open CFSG.KS.Raw
open CFSG.Sporadic.HeldB
open CertificateChecks.KernelSporSch
open CertificateChecks.KernelSpor
open CertificateChecks.KernelSporSch.HeO16
set_option maxRecDepth 400000

public theorem gen0_fix0 : (heGen 0)[0]! = 0 := by
  rw [PHeCheck.gen_eq 0 (by norm_num), unpackGet (by norm_num)]
  exact Nat.eq_of_beq_eq_true kA0

end CertificateChecks.KernelSporSch.HeF15
