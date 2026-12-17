module

public import CFSG.Quasithin.Recognition.M22UniqueDataInputs
public import Certificates.Kernel.LocalComp.WittLev

namespace CertificateChecks.KernelL34
open CertificateChecks.KernelSpor.M22Syl
open CertificateChecks.KernelLC.Witt
open CFSG.Quasithin.Asc94
set_option maxRecDepth 100000

public theorem k77a : wc (fun σ => ∀ y ∈ m22HexadL, σ y = y) I (fun x => Nat.beq x 0)
    (fun _ x => Nat.beq x 1) (fun _ _ x => Nat.beq x 2) = 16 :=
  Nat.eq_of_beq_eq_true (by quickRfl)

end CertificateChecks.KernelL34
