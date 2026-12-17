module

public import CFSG.Sporadic.Co2Cert.FaithfulCheckInputs
import CFSG.Certificates.Kernel.SporSch.PosTable
import Certificates.Kernel.SporSch.Co2M.Seeds

namespace CertificateChecks.KernelCo2Smith
open CFSG.Sporadic.Co2Cert
open CertificateChecks.KernelSporSch.Co2M
open CFSG.KS
open CFSG.KS.MatRep
set_option maxRecDepth 400000

public theorem hpt : ∀ j < 2300, (co2PosTable[co2PackedVecs[j]!]!).toNat = j := by
  intro j hj
  unfold co2PosTable
  exact posTable_get good.nodup good.lt (by rw [CertificateChecks.KernelSpor.Co2Faith.size_ok]; norm_num) (by rw [CertificateChecks.KernelSpor.Co2Faith.size_ok]; exact hj)

end CertificateChecks.KernelCo2Smith
