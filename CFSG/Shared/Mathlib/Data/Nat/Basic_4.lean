module

public import Certificates.Data.CFSGNative.Bridge.Fi23GPL
import Mathlib.Data.Bool.Basic
import Mathlib.Data.Nat.Basic

namespace CertificateChecks.Batch16007
open CFSG
open CFSG.Sporadic.Bridge.Fi23GPL.Native (rels powWord)
open CFSG
open CFSG.Sporadic.Bridge.Fi23GPL.Native (rels powWord)

public theorem y433M_square_mem_rels_0 : ∀ i < 10, [(i, true), (i, true)] ∈ rels := by
  decide +kernel

end CertificateChecks.Batch16007
