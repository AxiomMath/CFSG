module

public import CFSG.LocalAnalysis.AGLEmbedding.KFactProofs.SporCaseThreeC
public import CFSG.LocalAnalysis.AGLEmbedding.KFactProofs.SporadicCarrierFinite
public import CFSG.LocalAnalysis.SectionRank.Sporadic.OpsF3
import all CFSG.Blueprint.NativeSporadic
public import CFSG.LocalAnalysis.AGLEmbedding.KFactProofs.CoverPointSound
public import CFSG.LocalAnalysis.AGLEmbedding.KFactProofs.TcGenSound
import Certificates.Kernel.TcGen.F3Glue
public import CFSG.LocalAnalysis.AGLEmbedding.KFactProofs.McLThreeData
public import Certificates.Data.CFSGNative.CTP.StrongP

public section

namespace CFSG.AGLEmbedding

open CFSG.Blueprint CFSG.SectionRank CFSG.SectionRank.Native CFSG.AGLEmbedding.R3
  CFSG.AGLEmbedding.R3.McLThree


theorem sporCaseThreePrimeData_McL_three : SporCaseThreePrimeData (NativeSporadic.Carrier .McL) 3 :=
  sporCaseThreePrimeData_of_tc_cp (X := NativeSporadic.McL) (by norm_num)
    (tcGenDatum_of_check (spec3 21) (D := tcSpec) Nat.prime_three
      CertificateChecks.KernelTc.cert9417.1)
    (coverPointDatum_of_check (spec3 21) (D := cpSpec) Nat.prime_three
      CertificateChecks.KernelTc.cert9417.2.1 CertificateChecks.KernelTc.cert9417.2.2)

end CFSG.AGLEmbedding
