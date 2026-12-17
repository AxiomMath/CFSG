
module

public import Certificates.Kernel.SporSch.Co1.Stab2148

public section

namespace CertificateChecks.KernelSporSch.Co1Stab2148

open CFSG.KC.Enum CFSG.KS.Raw CFSG.KS.SporSch.M24 CFSG.KS.SporSch.VOrb
open CFSG.Sporadic.Co1Schreier CFSG.Sporadic.Co1Schreier.Native CFSG.Sporadic.SmallF2.Native
open CertificateChecks.KernelSporSch.Co1Stab CertificateChecks.KernelSporSch.Co1Packed
open CertificateChecks.KernelSporSch.Co1Orbs

theorem orb_proved : stabOrbCheck = true := by
  unfold stabOrbCheck
  rw [i0, i1, h0u, h1u, (invOKW_sound k0).1, (invOKW_sound k1).1, StabL.wf_unpack', StabL.wf_unpack']
  simp only [beq_self_eq_true, Bool.true_and, List.all_eq_true, List.mem_range]
  intro k hk
  rw [so]
  interval_cases k
  exacts [CertificateChecks.KernelSporSch.Co1Stab2148.e0, CertificateChecks.KernelSporSch.Co1Stab2148.e1, CertificateChecks.KernelSporSch.Co1Stab2148.e2, CertificateChecks.KernelSporSch.Co1Stab2148.e3]

theorem x_proved : stabXCheck = true := by
  unfold stabXCheck stabXCheckOf
  rw [full2]
  simp only [CertificateChecks.KernelSporSch.Co1Stab2148.qF, List.all_eq_true, List.mem_range]
  intro k hk
  interval_cases k
  exacts [x0, x1, x2, x3]

theorem mem_proved : memCheck = true := by
  unfold memCheck
  simp only [List.all_eq_true, List.mem_range]
  intro m hm
  interval_cases m
  exacts [CertificateChecks.KernelSporSch.Co1Stab2148.mc0, CertificateChecks.KernelSporSch.Co1Stab2148.mc1, CertificateChecks.KernelSporSch.Co1Stab2148.mc2]

end CertificateChecks.KernelSporSch.Co1Stab2148

end
