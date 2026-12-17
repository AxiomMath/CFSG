module
public import Certificates.Kernel.Co2HeavyK.Glue


public section

namespace CFSG.Sporadic.Co2Heavy

open CFSG.Blueprint CFSG.QuasithinUnique.Lin2.RankCert

theorem elemAbelianLt_co2P :
    ElemAbelianLt ↥CFSG.Sporadic.Co2Cert.co2P (2 ^ 11) :=
  ElemAbelianLt.of_mulEquiv (X := ↥CFSG.Sporadic.Co2Cert.co2P) (Y := NativeSporadic.Co2)
    CFSG.Sporadic.Co2Cert.co2PermEquiv.symm CertificateChecks.KernelCo2HeavyK.elemAbelianLt_co2K

end CFSG.Sporadic.Co2Heavy
