module

public import Certificates.Data.CFSGNative.Bridge.Fi23GPL

namespace CertificateChecks.Batch16009
open CFSG
open CFSG.Sporadic.Bridge.Fi23GPL.Native (rels)

public theorem fiRels_lt_0 : ∀ v ∈ rels, ∀ l ∈ v, l.1 < 10 := by
  decide +kernel

end CertificateChecks.Batch16009
