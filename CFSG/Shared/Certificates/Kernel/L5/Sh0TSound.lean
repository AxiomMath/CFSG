module

public import CFSG.GH74.GLS.C3.Layer2.L5C0Inputs
import CFSG.Certificates.Kernel.L5.HFCIdx
import CFSG.Certificates.Kernel.L5.Sh0TSound
import Certificates.Kernel.L5.Sh0Checks

namespace CertificateChecks.Batch5065
open CFSG
open CFSG.GH74
open CFSG.GH74.GLS
open CFSG.GH74.GLS.C3
open CFSG.GH74.GLS.C3.Layer2
open CFSG.GH74.GLS.C3.Layer2.L5
open CFSG.Certificates.Kernel
open Equiv
open CFSG.GH74.GLS.C3.Layer2
set_option maxRecDepth 100000

public theorem sh0_mul : mulClosedChkP Sh0L = true := by
  rw [L5S.sh0L_eq, PkCV.mulClosedChkP_map_ev]
  refine L5H.mulClosed_of_tab (n := 128) (mul := L5S.mF) ?_ ?_
  · have h := L5S.sh0L_length
    rwa [L5S.sh0L_eq, List.length_map] at h
  · intro a ha b hb
    obtain ⟨h1, h2⟩ := L5S.mF_spec L5S.sh0Chk_true ha hb
    refine ⟨h1, PkCV.ev_injective ?_⟩
    rw [PkCV.ev_mul, ← L5S.sh0L_getD, ← L5S.sh0L_getD, ← L5S.sh0L_getD]
    exact h2

end CertificateChecks.Batch5065
