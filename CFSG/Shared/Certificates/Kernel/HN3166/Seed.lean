module

public import Certificates.Data.Kernel.HNMultK
import CFSG.Certificates.Kernel.Common.Harness
import Certificates.Kernel.HN3166.Seed
import Certificates.Kernel.VecCert.WordProg

namespace CertificateChecks.KernelHN25550
open CFSG.KC.Ord
open CFSG.KC.HNMult
set_option maxRecDepth 400000

public theorem decL_eq (w : List ℕ) : decL w = w.map letC := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    change List.cons (letC c) (decL w) = _
    rw [ih, List.map_cons]

end CertificateChecks.KernelHN25550
