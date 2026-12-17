module

public import Certificates.Data.GF2W1112Co2U
import Certificates.Kernel.Co2U.Glue

public section

namespace Certificates

open CertificateChecks

end Certificates

end

namespace CertificateChecks.KernelCo2U
open CFSG.KC.Co2U
open CFSG.KC.Co1F2
open CFSG.KC.Co2InvS
open CFSG.KC.Co2Smith
open CFSG.GF2W1112
open CFSG.Sporadic.SmallF2.Native

public theorem check1 : w12UCheck1 () = true := by
  have hG := getElem_rows ch38957len_
  rw [w12UCheck1]
  simp only [rows_eq]
  rw [eqCheck_eq hG, ch38957a_, Bool.true_and, hG 0 (by decide), idRows_eq, w12UEqR_unpack,
    nthK_eq, ch38957e_]
  rfl

end CertificateChecks.KernelCo2U
