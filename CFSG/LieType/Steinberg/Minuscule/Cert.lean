module

public import CFSG.LieType.Steinberg.Minuscule.CertInputs
public import Certificates.Certificate115

public import CFSG.Blueprint.ChevalleyStrings
public import Certificates.Certificate113
public import Certificates.Certificate114

public section

namespace CFSG.LieType.Steinberg.Minuscule

open CFSG.Blueprint.Chevalley

namespace MinData

variable {τ : Tag} (D : MinData τ)

end MinData

theorem e6Data_check : e6Data.check = true := by
  simp only [MinData.check, CertificateChecks.Batch115.e6Data_checkWeights, CertificateChecks.Batch115.e6Data_checkWeylTable, CertificateChecks.Batch115.e6Data_checkSimple,
    CertificateChecks.Batch115.e6Data_checkWeyl, CertificateChecks.Batch115.e6Data_checkPairs, CertificateChecks.Batch115.e6Data_checkBraid, CertificateChecks.Batch115.e6Data_checkPGen, CertificateChecks.Batch115.e6Data_checkGrading,
    Bool.and_self]

theorem e7Data_check : e7Data.check = true := by
  simp only [MinData.check, CertificateChecks.Batch115.e7Data_checkWeights, CertificateChecks.Batch115.e7Data_checkWeylTable, CertificateChecks.Batch115.e7Data_checkSimple,
    CertificateChecks.Batch115.e7Data_checkWeyl, CertificateChecks.Batch115.e7Data_checkPairs, CertificateChecks.Batch115.e7Data_checkBraid, CertificateChecks.Batch115.e7Data_checkPGen, CertificateChecks.Batch115.e7Data_checkGrading,
    Bool.and_self]

end CFSG.LieType.Steinberg.Minuscule
