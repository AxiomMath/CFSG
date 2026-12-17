module

public import CFSG.Certificates.Kernel.SlpRelSound
public import Certificates.Kernel.Fi23M.Data

namespace CertificateChecks.KernelCentGenK.Fi23
open CFSG.KS.SlpRel
open CFSG.KD.Fi23M
set_option maxRecDepth 400000
set_option Elab.async false

public theorem cgW3 {R : List Nat} {a b c : Nat} {xs : List Nat} {p q x : Nat}
    (hq : wordV MUL ONE R [a, b, c] p = q) (h : wordV MUL ONE R xs q = x) :
    wordV MUL ONE R (a :: b :: c :: xs) p = x := by
  rw [← h, ← hq]
  unfold wordV
  rw [← List.foldl_append]
  rfl

end CertificateChecks.KernelCentGenK.Fi23
