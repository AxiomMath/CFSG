module

import Certificates.Kernel.L34Tw.Final
public import CFSG.LocalAnalysis.ComponentClassification.GrSLitL34TwRADefs

public section

namespace CFSG.ComponentClassification.GrSLit.L34Tw

open CFSG Subgroup CFSG.ComponentClassification.PSL3Four

theorem card_RA : Nat.card RA = 256 :=
  CertificateChecks.KernelLC.L34Tw.facts33101.1

theorem RA_le_R : RA ≤ R := by
  rw [RA, Subgroup.closure_le]
  intro x hx
  simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, SetLike.mem_coe] at hx
  rcases hx with hx | rfl | rfl
  · exact S_le_R (L34Facts.T0_le_S hx)
  · exact g₅_mem_R
  · exact g₆_mem_R

theorem RA_inf_S : RA ⊓ S = L34Facts.T0 :=
  CertificateChecks.KernelLC.L34Tw.facts33101.2

end CFSG.ComponentClassification.GrSLit.L34Tw
