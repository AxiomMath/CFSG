module

public import CFSG.Sporadic.Co2Jc.Native.Cocycle
import Certificates.Kernel.Co2Jc.Cocycle

namespace CertificateChecks.KernelCo2Jc
open CFSG.Sporadic.Co2Jc.Native
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option Elab.async false

public theorem cocycle_check : cocycleOK = true := by
  simp only [cocycleOK, cocycleChecks, dualOK, dualChecks, splitOK, splitChecks, List.all_cons,
    List.all_nil, id, coc_rel, coc_dualRowsLen, coc_dualPLen, coc_dualCombLen, coc_dualComb,
    coc_splitRowsLen, coc_xmaskLen, coc_combSplitLen, coc_gamma0Len, coc_fixT, coc_splitSol,
    coc_noW, coc_splitMask, Bool.and_true]

end CertificateChecks.KernelCo2Jc
