module

public import CFSG.Sporadic.Schreier.TitsCert
public import Certificates.Kernel.Sporadic.Tits.GroupT2264

namespace CertificateChecks.Batch7050
open CFSG
open CFSG.Sporadic.Schreier.Tits
open scoped MatrixGroups
open CertificateChecks.KernelSpor.Tits2264
set_option maxRecDepth 400000

public theorem T_le : T ≤ titsA := by
  unfold T
  rw [Subgroup.closure_le]
  rintro _ ⟨j, rfl⟩
  exact titsD_le_titsA (titsT_mem_titsD (i := j.val) (by omega))

end CertificateChecks.Batch7050
