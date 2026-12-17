module

public import CFSG.Sporadic.SmallOddCore.McLData
public import CFSG.Sporadic.Schreier.PairMcLCheck
public meta import CFSG.Sporadic.SmallOddCore.McLData
public meta import CFSG.Sporadic.Schreier.PairMcLCheck
public import CFSG.Sporadic.SmallOddCore.McLCheckInputs
import Certificates.Kernel.Sporadic.OddCore.MNF

public section

namespace CFSG.Sporadic.SmallOddCore

open CFSG.Sporadic.Th.Native CFSG.Sporadic.SmallOddCore.Native CFSG.Sporadic.Schreier
open CFSG.Monster.B.Co2.Native

theorem mcl_centDataOK :
    centDataOK 275 898128000 120000 mclPGTbls mclPGInvTbls mclSift mclOuterTbl mclSylowGenTbls
      mclSylowOrder mclRows = true :=
  CertificateChecks.KernelSpor.MNd.facts2284.2

end CFSG.Sporadic.SmallOddCore
