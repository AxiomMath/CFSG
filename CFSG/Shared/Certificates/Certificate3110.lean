module

public import Certificates.Data.CFSGNative.CTIB.Coset
public import Certificates.Kernel.BabyMonster.CTIB.CosetQData
public import Certificates.Kernel.BabyMonster.CTIB.QBridge
import Certificates.Certificate3110
import Certificates.Kernel.BabyMonster.CTIB.CosetQBind

namespace CertificateChecks.Batch3122
open CFSG.Monster.B.CTIB.Native
open CFSG.KC.BM
open CFSG.KC.BM.CosetQ
open CertificateChecks.KernelBM.CTIB
open CertificateChecks.KernelBM.CTIB.CosetQ
open CFSG.Monster.B.CTIB.Native
open CFSG.KC.BM
open CFSG.KC.BM.CosetQ
open CertificateChecks.KernelBM.CTIB
open CertificateChecks.KernelBM.CTIB.CosetQ

public theorem gA6_eq {j : ℕ} (hj : j < 15) :
    wordAut (genInvImgs ()) (centWordN 6 j) = arrOf (nthN Gs j) := by
  have h := words_of Certificates.certificate3110.1 (k := 6) (j := j) (by rw [Frame3135.rankOff6]; omega)
  rw [Frame3135.rankOff6] at h
  rw [h, word_imgs symFacts ct_eq _ (steps_of (by omega)), (wOK_eq (by omega)).1]

end CertificateChecks.Batch3122
