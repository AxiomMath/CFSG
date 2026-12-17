
module

public import CFSG.GH74.GLS.C3.Layer2.L5C5bInputs
import CFSG.Certificates.Kernel.L5.Fast
import CFSG.Certificates.Kernel.L5.Tables
import CFSG.Certificates.Kernel.L5.Sh0TSound
import CFSG.Certificates.Kernel.L5.HFCIdx
import Certificates.Kernel.L5.Sh0Checks
import CFSG.Shared.Certificates.Kernel.L5.Sh0TSound

@[expose] public section

open CFSG
open CFSG.GH74
open CFSG.GH74.GLS
open CFSG.GH74.GLS.C3
open CFSG.GH74.GLS.C3.Layer2
open CFSG.GH74.GLS.C3.Layer2.L5
open CFSG.Certificates.Kernel
open Equiv Perm Subgroup CFSG.GH74.GLS.C3.Prop121 CFSG.GH74.GLS.C3.Layer2 CFSG.GH74.GLS.C3.Layer2.Model

namespace CertificateChecks.Batch5065

set_option maxRecDepth 100000

private theorem Sh0L_eq : Sh0L = (List.finRange 16).flatMap fun v =>
    ((d8L.map PkCV.cOf).map PkCV.ev).map fun d => tr16 v * d := by
  rw [PkCV.Gs03.map_ev_cOf]
  rfl

private theorem sh0_codes : (Sh0L.map pcode).Nodup := by
  rw [Sh0L_eq]
  decide +kernel

private theorem sh0_inv : invClosedChkP Sh0L = true := by
  rw [← PkCV.Gs03.map_ev_cOf Sh0L, PkCV.invClosedChkP_map_ev, Sh0L_eq]
  decide +kernel

public theorem mt0Chk_true_0 : mt0Chk = true := KT.mt0Chk_of sh0_codes sh0_mul L5S.sh0L_length

public theorem inv0Chk_true_1 : inv0Chk = true := KT.inv0Chk_of sh0_codes sh0_inv L5S.sh0L_length

public theorem one0Chk_true_2 : decide (Sh0L.getD 0 1 = 1) = true := by
  decide +kernel

public theorem idx0Chk_true_3 : idx0Chk = true := by
  unfold idx0Chk idx0
  rw [← PkCV.Gs03.map_ev_cOf d8L, Sh0L_eq]
  decide +kernel

end CertificateChecks.Batch5065

namespace Certificates

end Certificates
