module

public import Certificates.Kernel.VecCert.Gen
public import Certificates.Data.CFSGNative.HS.Data
public meta import Certificates.Data.CFSGNative.HS.Data

public section

set_option maxRecDepth 200000

#kvec CertificateChecks.KernelVec.HS CFSG.Sporadic.HS.Native.hsData 256

end

namespace CFSG.KD.LQT.C4140
open CFSG.Sporadic.HS.Native (hsData)
set_option maxRecDepth 400000
set_option maxHeartbeats 0

public theorem n_eq : (hsData ()).n = 1100 := rfl

end CFSG.KD.LQT.C4140
