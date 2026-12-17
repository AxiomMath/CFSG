module

public import CFSG.Sporadic.Recognition.LyonsAmalgamTrInputs
import Certificates.Kernel.LyTr.Tr

namespace CertificateChecks.KernelLyBase
open CertificateChecks.KernelLyTr
open CFSG.Sporadic.Recognition.LyonsSims
set_option maxRecDepth 400000

public theorem trCheck_true : Ly243.trCheck = true := by
  simp only [Ly243.trCheck, tablesOK_of, permutesOK_of, fixZeroOK_of, kSwapOK_of, txyKerOK_of,
    txyEnumOK_of, txyCenterOK_of, cosetOK_of, kCompatOK_of, Bool.and_self]

end CertificateChecks.KernelLyBase
