module

public import Certificates.Certificate725002
import CFSG.Mathlib.Data.Bool.Basic
import Certificates.Kernel.SchreierFam.He725F

public section

namespace CFSG.SectionRank.QTK.Insp443.He

open CFSG.Monster.B.Co2.Native CFSG.Certificates.Native CFSG.Sporadic.Schreier.PairNative
  CFSG.Quasithin.KGC31 CFSG.Quasithin.KGC31.Native CFSG.Quasithin.KGC31.He _root_.Certificates

theorem k_he_letters : [x7W, c7W].all (lettersOK 2) = true :=
  Bool.and_elim_left (Bool.and_elim_left (Bool.and_elim_left (Bool.and_elim_left CertificateChecks.KernelSchreierFam.He725.part1)))

theorem k_he_x7a : fixB bs [wA x7W] 7 = true :=
  Bool.and_elim_right (Bool.and_elim_left (Bool.and_elim_left (Bool.and_elim_left CertificateChecks.KernelSchreierFam.He725.part1)))

theorem k_he_x7b : fixB bs [wA x7W] 1 = false := by
  have h := Bool.and_elim_right (Bool.and_elim_left (Bool.and_elim_left CertificateChecks.KernelSchreierFam.He725.part1))
  simpa using h

theorem k_he_normX : normsW bs qA (wA x7W) (wAi x7W) = true :=
  Bool.and_elim_right (Bool.and_elim_left CertificateChecks.KernelSchreierFam.He725.part1)

theorem k_he_normC : normsW bs qA (wA c7W) (wAi c7W) = true :=
  Bool.and_elim_right CertificateChecks.KernelSchreierFam.He725.part1

theorem k_he_chain :
    rawChainOK 8330 (arrO l7S l7GenW.length) l7S (arrBase l7B) l7Wd 4 = true :=
  Bool.and_elim_left CertificateChecks.KernelSchreierFam.He725.part2

theorem k_he_ord : (rawOrbitSizes 8330 l7S (arrBase l7B)).prod = 21504 :=
  beq_nat (Bool.and_elim_right CertificateChecks.KernelSchreierFam.He725.part2)

end CFSG.SectionRank.QTK.Insp443.He

end
