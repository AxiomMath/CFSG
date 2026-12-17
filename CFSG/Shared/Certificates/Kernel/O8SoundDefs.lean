module

public import CFSG.Certificates.Kernel.O8SoundDefs
public import Certificates.Kernel.OmegaEight.OrthGens

namespace CertificateChecks.KernelO8
open CFSG.KC.O8
open CFSG.EvenSmallLie.OmegaEight
open CFSG.EvenSmallLie.OmegaEight.Stage1

public theorem gM : ∀ s < 6, genRows .minus s = decR (mat GMinus s) := by
  intro s hs
  interval_cases s <;> rfl

end CertificateChecks.KernelO8

namespace CertificateChecks.KernelO8
open CFSG.KC.O8
open CFSG.EvenSmallLie.OmegaEight
open CFSG.EvenSmallLie.OmegaEight.Stage1

public theorem gP : ∀ s < 6, genRows .plus s = decR (mat GPlus s) := by
  intro s hs
  interval_cases s <;> rfl

end CertificateChecks.KernelO8
