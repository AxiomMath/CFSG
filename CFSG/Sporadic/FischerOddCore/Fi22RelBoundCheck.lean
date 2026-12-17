module

public import Certificates.Data.CFSGNative.FischerOddCore.Checks
public meta import Certificates.Data.CFSGNative.FischerOddCore.Checks
public import CFSG.Sporadic.FischerOddCore.Fi22RelBoundCheckInputs
import Certificates.Kernel.Sporadic.Fi22.N2070Final

public section

namespace CFSG.Sporadic.FischerOddCore

open CFSG.Monster.B.Co2.Native CFSG.Certificates.Native CFSG.Monster.B.Fischer
open CFSG.Sporadic.FischerOddCore.Native

theorem fi22RelBound_check :
    (allLt 3510 fun x =>
      fi22Nbr[fi22GraphOuterArr[x]!]! == imgSorted fi22GraphOuterArr fi22Nbr[x]!) =
      true ∧
    fi22InP (fi22CentArr 79) = false ∧
    fi22InP (compA 3510 fi22GraphOuterArr (fi22CentArr 79)) = true ∧
    eqA 3510 (compA 3510 (fi22CentArr 79) (fi22ExtArr 22))
      (compA 3510 (fi22ExtArr 22) (fi22CentArr 79)) = true ∧
    (∀ c < 4, ∀ x ∈ fi22CentRefPoints.getD c [], x < 3510) :=
  CertificateChecks.KernelSpor.N2070.facts2070.1

theorem fi22RelBound_check1 : fi22RelBoundOK 1 = true :=
  CertificateChecks.KernelSpor.N2070.facts2070.2.1

theorem fi22RelBound_check2 : fi22RelBoundOK 2 = true :=
  CertificateChecks.KernelSpor.N2070.facts2070.2.2.1

theorem fi22RelBound_check3 : fi22RelBoundOK 3 = true :=
  CertificateChecks.KernelSpor.N2070.facts2070.2.2.2.1

theorem fi22RelBound_check4 : fi22RelBoundOK 4 = true :=
  CertificateChecks.KernelSpor.N2070.facts2070.2.2.2.2

end CFSG.Sporadic.FischerOddCore
