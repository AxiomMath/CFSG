module

public import Certificates.Certificate3952

public section

namespace CFSG.LieType.Chevalley

open CFSG.Blueprint.Chevalley

theorem card_kernelPosStabilizer_le_E8 :
    ∀ ρ < e8SignReps.length,
    Nat.card (kernelPosStabilizer (maskChar (τ := .E8) (listMask (e8SignReps.getD ρ [])))) ≤ 1 := by
  intro ρ hρ
  have hlen : e8SignReps.length = 3 := rfl
  rw [hlen] at hρ
  interval_cases ρ
  · exact (StabCert.card_kernelPosStabilizer_le CertificateChecks.Batch113.e8Certificate_check CertificateChecks.Batch3952.e8SignStab0_check_1).trans
      CertificateChecks.Batch3952.e8SignStab0_passing_2
  · exact (StabCert.card_kernelPosStabilizer_le CertificateChecks.Batch113.e8Certificate_check CertificateChecks.Batch3952.e8SignStab1_check_3).trans
      CertificateChecks.Batch3952.e8SignStab1_passing_4
  · exact (StabCert.card_kernelPosStabilizer_le CertificateChecks.Batch113.e8Certificate_check CertificateChecks.Batch3952.e8SignStab2_check_5).trans
      CertificateChecks.Batch3952.e8SignStab2_passing_6

end CFSG.LieType.Chevalley
