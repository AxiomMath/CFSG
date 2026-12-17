module

public import CFSG.Certificates.Kernel.U52.PackEq
public import Certificates.Kernel.U52.LettersF
import Certificates.Kernel.U52.BindF

namespace CertificateChecks.Batch7773
open CFSG.KC.Enum
open CFSG.KS
open CFSG.KS.WordF
open CertificateChecks.KernelU52F
set_option maxRecDepth 400000

public theorem rL5 : ∀ i < 5, Rng 462 9 (LFP i) ∧ Rng 462 9 (LFPI i) := fun i hi =>
  ⟨fun x hx => (lf_range i hi x hx).1, fun x hx => (lf_range i hi x hx).2⟩

end CertificateChecks.Batch7773
