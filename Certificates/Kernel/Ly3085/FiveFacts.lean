module


public import Certificates.Kernel.Ly3085.Five.Cover

public section

namespace CertificateChecks.KernelLy.Omega

open CFSG.Sporadic.Ly CFSG.Sporadic.Ly.Omega

/-- The five-facts certificate for `Ly`, given a proof of `LySeed`. -/
theorem fiveFacts (h : LySeed) :
    LyFiveFacts h :=
  fiveFacts_of h

end CertificateChecks.KernelLy.Omega

