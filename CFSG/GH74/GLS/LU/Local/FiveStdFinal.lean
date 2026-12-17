module

public import CFSG.GH74.GLS.LU.Local.FiveStdLeaf
import Certificates.Kernel.FiveStd.RepGlue
public meta import CFSG.GH74.GLS.LU.Local.FiveStdInputs

public section

namespace CFSG.GH74.GLS.LU.Local.Five

theorem fiveModelLeaves_of_check : FiveModelBaseLeaf ∧ FiveModelLeaf :=
  ⟨fiveModelBaseLeaf_of_check CertificateChecks.FiveStd.five_std_check,
    fiveModelLeaf_of_check CertificateChecks.FiveStd.five_std_check⟩

end CFSG.GH74.GLS.LU.Local.Five
