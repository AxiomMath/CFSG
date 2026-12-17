module

public import CFSG.Sporadic.SmallOddCore.HSData
import CFSG.Certificates.Kernel.Spor.PrimSound
import Certificates.Kernel.LocalQT.SV.C4126TB

namespace CertificateChecks.KernelSporSch.HS72
open CFSG.KS
open CFSG.KS.Raw
open CFSG.KS.Prim
open CFSG.KD.LQT.C4126
open CFSG.Sporadic.SmallOddCore
open CFSG.Monster.B.Co2
set_option maxRecDepth 4000

public theorem permOK_T {k : Nat} (hk : k < 43) : permOK 3850 (hsCentTbl k) = true := by
  obtain ⟨h1, h2⟩ := invEqK_sound (allN_spec hc_perms k hk)
  unfold CFSG.Sporadic.SmallOddCore.permOK
  rw [hsCentTbl_eq hk, h1]
  exact h2

end CertificateChecks.KernelSporSch.HS72
