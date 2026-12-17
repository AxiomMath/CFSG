module

public import Certificates.Data.Kernel.SmithL6KF
public import Certificates.Kernel.SmithL6K.Data
public import Certificates.Kernel.SmithL6K.DataF
import CFSG.Init.Data.List.Basic

public section

namespace CertificateChecks.KernelSmithL6K

open CFSG.SmithL6 CFSG.SmithL6.K

theorem fWord_ok : fWordK tvc tcl wtd fs0 fe = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem fPlane_ok : fPlaneK tvc tcl fe fp = true := by
  unfold fPlaneK
  rw [Bool.and_eq_true]
  refine ⟨?_, CFSG.all_of_take_drop _ 489 ?_ (CFSG.all_of_take_drop _ 489 ?_
    (CFSG.all_of_take_drop _ 489 ?_ ?_))⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

end CertificateChecks.KernelSmithL6K
