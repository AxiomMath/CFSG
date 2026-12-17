module

public import Certificates.Data.Kernel.PkPow
public import Certificates.Kernel.Sporadic.OddCore.CentGlue
import CFSG.Certificates.Kernel.Spor.PcompFacts

namespace CertificateChecks.KernelSpor.B24603
open CFSG.KC.Enum
open CFSG.KS
open CFSG.KS.MulH
open CFSG.KC.PkPow
set_option maxRecDepth 400000

public theorem pows (P : Nat) : Pows 6156 13 P (ppw 6156 13 P) :=
  ⟨rfl, fun e => CFSG.KS.PF.strictN_eqP (ppw 6156 13 P e) (fun q => pcomp 6156 13 (mask 13) P q)⟩

end CertificateChecks.KernelSpor.B24603
