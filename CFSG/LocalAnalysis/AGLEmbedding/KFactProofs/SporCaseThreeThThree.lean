module

public import CFSG.LocalAnalysis.AGLEmbedding.KFactProofs.SporCaseThreeC
public import CFSG.LocalAnalysis.AGLEmbedding.KFactProofs.ThThreeTc
public import CFSG.LocalAnalysis.AGLEmbedding.KFactProofs.ThThreeCp
import Certificates.Kernel.MatCert.Glue
public import CFSG.LocalAnalysis.AGLEmbedding.KFactProofs.ThThreeInputs

public section

namespace CFSG.AGLEmbedding

open CFSG.Blueprint CFSG.SectionRank CFSG.SectionRank.Native CFSG.AGLEmbedding.R3

section


instance finite_carrier_Th_three : Finite (NativeSporadic.Carrier .Th) :=
  inferInstanceAs (Finite NativeSporadic.Th)

theorem tcGenDatum_Th_three :
    TCGenDatum NativeSporadic.Th 3 :=
  tcGenDatum_of_zcheck (D := thTzSpec) Nat.prime_three CertificateChecks.KernelMC.thTz

theorem coverPointDatum_Th_three :
    CoverPointDatum NativeSporadic.Th 3 :=
  coverPointDatum_of_zcheck (D := thCzSpec) Nat.prime_three CertificateChecks.KernelMC.thCz

theorem sporCaseThreePrimeData_Th_three :
    SporCaseThreePrimeData (NativeSporadic.Carrier .Th) 3 :=
  sporCaseThreePrimeData_of_tc_cp (X := NativeSporadic.Th) (by norm_num) tcGenDatum_Th_three
    coverPointDatum_Th_three

end

end CFSG.AGLEmbedding
