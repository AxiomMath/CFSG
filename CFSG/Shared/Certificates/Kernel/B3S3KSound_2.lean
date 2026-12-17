module

public import CFSG.Certificates.Kernel.B3S3KSound
import CFSG.Certificates.Kernel.Misc.ArrBind

namespace CertificateChecks.KernelTc.He
open CFSG.KS
open CFSG.KS.Raw
open CFSG.KC.B3S3K
open CFSG.KC.Misc.ArrEnum
open scoped commutatorElement
set_option maxRecDepth 400000

public theorem bind_of {a : Array (Array Nat)} {m n w : Nat} {F : Nat → Nat} {g : Nat}
    (hs : a.size = m) (hg : g = m) (h : ∀ j < m, arrBind a[j]! n w (F j) = true) :
    BindA n w a g F := by
  subst hg
  exact ⟨hs, fun j hj => arrBind_sound (h j hj)⟩

end CertificateChecks.KernelTc.He
