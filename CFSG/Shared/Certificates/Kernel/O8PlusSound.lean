module

public import Certificates.Data.Kernel.O8.NodeM
public import Certificates.Kernel.OmegaEight.PlusNodeData
import CFSG.Certificates.Kernel.Common.Harness
import CFSG.Certificates.Kernel.O8MaskProved
import CFSG.Certificates.Kernel.O8PlusSound

namespace CertificateChecks.KernelO8
open CFSG.KC.O8

public theorem sw_eq : PnSW = swarK := by
  have h : (PnSW == swarK) = true := by quickRfl
  exact eq_of_beq h

end CertificateChecks.KernelO8
