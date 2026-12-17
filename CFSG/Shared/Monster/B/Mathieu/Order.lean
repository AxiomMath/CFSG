module

public import CFSG.Certificates.Kernel.Spor.BindList
public import CFSG.Monster.B.Mathieu.Order

namespace CertificateChecks.KernelAS91Sx.Sx664OC
open CFSG
open CFSG.Monster.B.Mathieu
open CFSG.KS
open CFSG.KS.Raw
set_option maxRecDepth 400000

public theorem img_of_bind {g : Equiv.Perm (Fin 24)} {l : List Nat} {P : Nat} (hl : l = imageList g)
    (h : bindListK 24 5 P l = true) : imageList g = (unpack 24 5 P).toList := by
  rw [← hl, ← toArray_eq_of_bindListK h]

end CertificateChecks.KernelAS91Sx.Sx664OC
