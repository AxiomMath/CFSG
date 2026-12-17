module

public import Certificates.Data.Kernel.Spor.BaseEq
import Mathlib.Basic.IsEmpty.Defs

namespace CertificateChecks.KernelSpor.S8147

public theorem allL_iff {ps : List Nat} {f : Nat → Bool} : CFSG.KS.BaseEq.allL ps f = true ↔ ∀ p ∈ ps, f p = true := by
  induction ps with
  | nil => simp [CFSG.KS.BaseEq.allL]
  | cons q ps ih =>
    change bAnd(f q, CFSG.KS.BaseEq.allL ps f) = true ↔ _
    rw [CFSG.KC.C690.gcBA, Bool.and_eq_true, ih]
    simp

end CertificateChecks.KernelSpor.S8147
