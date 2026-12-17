module

public import Certificates.Kernel.SchreierFam.J3Cq

namespace CertificateChecks.KernelSchreierFam.J3CqBind
open CFSG
open CFSG.ClassicalInvolution
open CFSG.ClassicalInvolution.J3Data
open CFSG.KC.Enum
open CFSG.KS
open CFSG.KS.Raw
open CertificateChecks.KernelSchreierFam.J3Cq

public theorem sy_eq : ∀ j < 4,
    SY.S j = wordK 20520 15 (mask 15) (pidn 20520 15) KK KKI sWordsK[j]! := by
  intro j hj
  interval_cases j
  · have e := Nat.eq_of_beq_eq_true s0_eq
    exact e
  · have e := Nat.eq_of_beq_eq_true s1_eq
    exact e
  · have e := Nat.eq_of_beq_eq_true s2_eq
    exact e
  · have e := Nat.eq_of_beq_eq_true s3_eq
    exact e

end CertificateChecks.KernelSchreierFam.J3CqBind

namespace CertificateChecks.KernelSchreierFam.J3CqBind
open CFSG
open CFSG.ClassicalInvolution
open CFSG.ClassicalInvolution.J3Data
open CFSG.KC.Enum
open CFSG.KS
open CFSG.KS.Raw
open CertificateChecks.KernelSchreierFam.J3Cq

public theorem kk_eq : ∀ h < 2,
    KK h = wordK 20520 15 (mask 15) (pidn 20520 15) AB ABI kWordsAB[h]! := by
  intro h hh
  interval_cases h
  · exact k0_wordJ.symm
  · exact k1_wordJ.symm

end CertificateChecks.KernelSchreierFam.J3CqBind

namespace CertificateChecks.KernelSchreierFam.J3CqBind
open CFSG
open CFSG.KS
open CertificateChecks.KernelSchreierFam.J3Cq

public theorem abi_eq : ∀ h < 2, ABI h = pinvS 20520 15 (mask 15) (AB h) := by
  intro h hh
  interval_cases h
  · have e := Nat.eq_of_beq_eq_true ai_eq
    exact e
  · have e := Nat.eq_of_beq_eq_true bi_eq
    exact e

end CertificateChecks.KernelSchreierFam.J3CqBind

namespace CertificateChecks.KernelSchreierFam.J3CqBind
open CFSG
open CFSG.KC.Misc.ArrEnum
open CertificateChecks.KernelSchreierFam.J3Cq

public theorem ab_perm : ∀ h < 2, permB 20520 15 (AB h) = true := by
  intro h hh
  interval_cases h
  · exact a_perm
  · exact b_perm

end CertificateChecks.KernelSchreierFam.J3CqBind

namespace CertificateChecks.KernelSchreierFam.J3CqBind
open CFSG
open CFSG.KS
open CertificateChecks.KernelSchreierFam.J3Cq

public theorem kki_eq : ∀ h < 2, KKI h = pinvS 20520 15 (mask 15) (KK h) := by
  intro h hh
  interval_cases h
  · have e := Nat.eq_of_beq_eq_true ki0_eq
    exact e
  · have e := Nat.eq_of_beq_eq_true ki1_eq
    exact e

end CertificateChecks.KernelSchreierFam.J3CqBind
