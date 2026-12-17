module

public import CFSG.Sporadic.SmallOddCore.HeLocalCheckInputs
import Certificates.Kernel.Sporadic.OddCore.HLF

namespace CertificateChecks.KernelLQT.He4148
open CFSG.Sporadic.HeldB
open CFSG.Sporadic.SmallOddCore
open CFSG.PSL3Four.Native
set_option maxRecDepth 400000

public theorem d_cert : ClassCert 105 heDGens heDInvs heDEnum 10 heDClassWords heDClassSizes
    heDOrbits := by
  obtain ⟨-, -, ⟨hD, -, -⟩, ⟨hO, -, horb, hnot, hw, h0⟩, hcov, -⟩ := KernelSpor.HeL.facts2275
  refine ⟨hD, hw, h0, horb, hnot, fun k hk => ?_⟩
  obtain ⟨l, hl, hf⟩ := cover_of_coverAllOK hcov k hk
  exact ⟨l, hO ▸ hl, hf⟩

end CertificateChecks.KernelLQT.He4148
