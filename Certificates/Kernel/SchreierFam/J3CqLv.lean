module

public import Certificates.Kernel.SchreierFam.J3Cq
public import Certificates.Kernel.Sporadic.RawGenSplitQ

set_option maxRecDepth 400000

set_option Elab.async false

#ks_rawchain_sl2_lvq CertificateChecks.KernelSchreierFam.J3Cq.SY 0 0 8 1
#ks_rawchain_sl2_lvp CertificateChecks.KernelSchreierFam.J3Cq.SY 0 8 1283
#ks_rawchain_sl2_lvp CertificateChecks.KernelSchreierFam.J3Cq.SY 1 0 1283
#ks_rawchain_sl2_lvp CertificateChecks.KernelSchreierFam.J3Cq.SY 2 0 1283
#ks_rawchain_sl2_join CertificateChecks.KernelSchreierFam.J3Cq.SY

namespace CertificateChecks.Batch9303
open CFSG
open CFSG.KC.Enum
open CFSG.KS
open CFSG.KS.Raw
open CertificateChecks.KernelSchreierFam.J3Cq

public theorem sy_perm :
    allN 4 (fun j => permOK 20520 15 (mask 15) (20520 * 15) (SY.S j) (SY.SI j)) = true := by
  have h := SY.head
  unfold CFSG.KS.Raw.headK at h
  simp only [bAnd_iff] at h
  exact h.2.2.2.2.1

end CertificateChecks.Batch9303
