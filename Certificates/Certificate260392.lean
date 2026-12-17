module

public import Certificates.Data.SmithB45ExcRuData
import Certificates.Kernel.B45.C260392K
import Certificates.Data.Kernel.B45Perm.Defs
import Certificates.Data.SmithB45ExcHSData
import Certificates.Kernel.LocalQT.SV.C4126T
import Certificates.Kernel.SporSch.Ru.Gens
import CFSG.Certificates.Kernel.Common.Harness
import CFSG.Certificates.Kernel.B45PermSound
import CFSG.Certificates.Kernel.Spor.RawOrbGrp
import CFSG.Shared.Certificates.Kernel.LocalQTTcPSound
import CFSG.Shared.LocalAnalysis.QuasithinUnique.Constrained.L246B42RuCheckInputs

namespace CertificateChecks.Batch260392

open CFSG.KS.Raw CFSG.KC.LQT.TC CFSG.KC.B45P CFSG.Quasithin.B45Exc.Ru CFSG.Quasithin.B45Exc.Tab
  CFSG.QuasithinUnique.Bridge.RuExcl CertificateChecks.KernelSporSch.RuG

public theorem ru_b29 : ruB29Check = true := by
  unfold ruB29Check ruGens
  rw [CFSG.KD.W4E.RuE25.gens_eq, a0P]
  exact b45OrdK_sound CFSG.KD.B45.C260392.b29K

end CertificateChecks.Batch260392

public section

namespace Certificates

open CertificateChecks

end Certificates
