module

public import CFSG.RankThree.Native.Fi22FiveArrays
import CFSG.Certificates.Kernel.Common.Loop

namespace CertificateChecks.KernelI242
open CFSG.RankThree.Native
set_option maxRecDepth 400000

public theorem dgen1 (i : Nat) : (fi22FiveDGenArrs i)[1]! = (fi22FiveCGenArrs i)[2]! := by
  unfold fi22FiveDGenArrs
  exact CFSG.KC.Co2SmithS.get2_one _ _

end CertificateChecks.KernelI242
