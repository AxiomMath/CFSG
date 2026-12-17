module

public import CFSG.Certificates.CosetFacts
public import CFSG.Sporadic.Bridge.M11Data

namespace CertificateChecks.Batch110
open CFSG
open CFSG.Sporadic
open CFSG.Sporadic.Bridge
open CFSG.Sporadic.Bridge.M11Data
open CFSG
open CFSG.Sporadic
open CFSG.Sporadic.Bridge
open CFSG.Sporadic.Bridge.M11Data
open CFSG.Certificates.CosetEnumeration

public theorem liveCount_eq : liveCount live 25648 = 7920 := by
  decide +kernel

end CertificateChecks.Batch110
