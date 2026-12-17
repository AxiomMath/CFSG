
module

public import CFSG.GH74.E2.SD16CertBase

public import CFSG.GH74.E2.AutCert
public import CFSG.CharacterTheory.Semidihedral.NormalForm
public meta import Mathlib
public meta import CFSG.CharacterTheory.Semidihedral.Model
public import CFSG.GH74.E2.SD16CertInputs
public meta import CFSG.GH74.E2.SD16CertInputs
public import Certificates.Certificate5018

public section

namespace CFSG.GH74.E2

open CFSG.Semidihedral

section Relations

variable {M : Type*} [Group M]

end Relations

section Certificate

variable (m : ℕ)

section Decidability

variable [NeZero m]

end Decidability

end Certificate

section Instances

theorem fix_SD16_Q8 : ∀ ψ : MulAut (SD16M × QuaternionGroup 2),
    ψ (gc 2 ^ 2) ∈ Subgroup.center _ → ψ (gc 2 ^ 2) = gc 2 ^ 2 :=
  fix_of_search 2 _ _ _ _ CertificateChecks.Batch5018.relA_Q8_1 CertificateChecks.Batch5018.relB_Q8_2 CertificateChecks.Batch5018.relC_Q8_3 CertificateChecks.Batch5018.searchOK_Q8_4

theorem fix_SD16_Q16 : ∀ ψ : MulAut (SD16M × QuaternionGroup 4),
    ψ (gc 4 ^ 4) ∈ Subgroup.center _ → ψ (gc 4 ^ 4) = gc 4 ^ 4 :=
  fix_of_search 4 _ _ _ _ CertificateChecks.Batch5018.relA_Q16_5 CertificateChecks.Batch5018.relB_Q16_6 CertificateChecks.Batch5018.relC_Q16_7 CertificateChecks.Batch5018.searchOK_Q16_8

end Instances

end CFSG.GH74.E2
