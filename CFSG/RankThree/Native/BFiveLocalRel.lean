module

public import CFSG.Monster.B.Pinned.Primes.FiveSubgroup
public import Certificates.Certificate20951
import Certificates.Kernel.BabyMonster.Five.Facts

public section

namespace CFSG.RankThree.Native

open CFSG.Monster.B CFSG.Monster.B.Pinned CFSG.Monster.B.Bin CFSG.Monster.B.Primes.Native
  CFSG.Blueprint

theorem bFiveRel :
    FiveLocal.Rel xFive hFive qFive zFive where
  commData := CertificateChecks.Batch20951.MFive_eq_f5M_3 ▸ commData_five
  z_eq := rfl
  orderOf_x := orderOf_xFive
  conj_x i := by
    rw [conj_qFive i]
    simp only [CertificateChecks.Batch20951.fiveActRows_val_4, CertificateChecks.Batch20951.fiveActC_val_5]
  conj_xz := pinned_B_five_primary_exact_relations.2.2.2.2.2.2.1
  conj_h i := by
    rw [CertificateChecks.KernelBM.Five.fact8120.1 i]
    simp only [CertificateChecks.Batch20951.bFiveHRows_val_6, CertificateChecks.Batch20951.bFiveHC_val_7]
  conj_hz := by rw [CertificateChecks.KernelBM.Five.fact8120.2, sq]

end CFSG.RankThree.Native
