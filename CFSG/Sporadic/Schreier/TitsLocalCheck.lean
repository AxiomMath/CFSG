module

public meta import CFSG.Sporadic.Schreier.TitsData
public meta import CFSG.Sporadic.Schreier.TitsArrays
public meta import CFSG.Sporadic.Schreier.TitsBasic
public meta import Certificates.Data.CFSGNative.Schreier.Check
public meta import Certificates.Data.CFSGNative.MonsterB.Co2Chain
public meta import Certificates.Data.CFSGNative.MonsterB.Co2Data
public import CFSG.Sporadic.Schreier.TitsLocalCheckInputs
public import Certificates.Certificate2268
import Certificates.Kernel.Sporadic.Tits.Final2268

public section

namespace CFSG.Sporadic.Schreier.Tits

open CFSG.Certificates.Native CFSG.Monster.B.Co2.Native

theorem titsLocalData_letters : (titsLocalWords.all fun ws => ws.all (lettersOK 13)) = true :=
  CertificateChecks.KernelSpor.Tits2268.data.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem titsLocalData_uv : ∀ j < 2, lettersOK 4 (titsU j) = true ∧ lettersOK 4 (titsV j) = true :=
  CertificateChecks.KernelSpor.Tits2268.data.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem titsLocalData_derivLen : titsDerivedDerivations.length = 11 :=
  CertificateChecks.KernelSpor.Tits2268.data.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

end CFSG.Sporadic.Schreier.Tits
