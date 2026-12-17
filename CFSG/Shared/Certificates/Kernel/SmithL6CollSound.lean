module

public import Certificates.Data.Kernel.SmithL6Coll
public import Certificates.Kernel.SmithL6K.Data
import CFSG.Certificates.Kernel.SmithL6CollSound
import Certificates.Kernel.SmithL6K.Pins

namespace CertificateChecks.KernelSmithL6K
open CFSG.SmithL6
open CFSG.SmithL6.CollK
open CFSG.SmithE (applyCols)

public theorem apK_tcl {k : Nat} (hk : k < 1953) (x : Nat) :
    apK (tcl.getD k []) x = applyCols (tvCols k) x := by
  rw [← tvCols_eq hk, ← applyCols_toArray, Array.toArray_toList]

end CertificateChecks.KernelSmithL6K
