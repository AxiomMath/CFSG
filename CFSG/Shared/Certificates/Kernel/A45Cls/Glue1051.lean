module

public import Certificates.Data.OmegaF1051Facts
import Certificates.Kernel.A45Cls.Glue1051

namespace CertificateChecks.KernelA45

public theorem facts1051 :
    Certificates.OmegaF1051.Facts :=
  ⟨z_sq, z_ne, z_T0.1, z_T0.2, card_CZ, card_CPZ, card_Q0, fun _ => mem_q0l, nodup_q0l,
    q_le_oTwo, q_normal, fun U hUA hUz hQU _ n hn hidx => ext1051 U hUA hUz hQU n hn hidx⟩

end CertificateChecks.KernelA45
