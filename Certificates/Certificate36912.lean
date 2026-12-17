module

public import Certificates.Kernel.Sporadic.Fi24Pump.Glue
import Certificates.Kernel.Sporadic.Fi24OrbL.Facts

public section

namespace Certificates

open CertificateChecks

theorem certificate36912 : 
    CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Three.Fi24PumpFacts :=
  CFSG.KD.Fi24Pump.fi24PumpFacts_of_letters KernelFi24OrbL.pairG_LN

end Certificates
