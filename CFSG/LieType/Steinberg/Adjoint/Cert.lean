module

public import CFSG.LieType.Steinberg.Adjoint.CertInputs
public import Certificates.Certificate117

public import CFSG.Blueprint.ChevalleyStrings
public import Certificates.Certificate113
public import Certificates.Certificate114


public section

namespace CFSG.LieType.Steinberg.Adjoint

open CFSG.Blueprint.Chevalley

namespace AVec

end AVec

namespace AdjData

variable {τ : Tag} (D : AdjData τ)

end AdjData

theorem f4Data_check : f4Data.checkTables = true ∧ f4Data.checkSimple = true ∧
    f4Data.checkWeyl = true ∧ f4Data.checkPairs = true :=
  ⟨CertificateChecks.Batch117.f4Data_checkTables, CertificateChecks.Batch117.f4Data_checkSimple, CertificateChecks.Batch117.f4Data_checkWeyl, CertificateChecks.Batch117.f4Data_checkPairs⟩

end CFSG.LieType.Steinberg.Adjoint
