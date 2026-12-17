module

public import CFSG.GF2Type.Smith1979W3.SuzL34Input
public import CFSG.GF2Type.Smith1979W3.T1216NoPGL27
public import CFSG.Sporadic.SuzRecog.SuzL34Cert.ChecksBase
import Certificates.Kernel.Sporadic.OddCore.SuzBtBG
import Certificates.Kernel.Sporadic.OddCore.SuzBtCG
import Certificates.Kernel.Sporadic.OddCore.SuzBtFG
import Certificates.Kernel.Sporadic.OddCore.SuzBtLG
import Certificates.Kernel.Sporadic.OddCore.SuzBtOG
import Certificates.Kernel.Sporadic.OddCore.SuzBtQG
import Certificates.Kernel.Sporadic.OddCore.SuzBtTG
import Certificates.Kernel.Sporadic.OddCore.SuzBtVG
import Certificates.Kernel.Sporadic.OddCore.SuzBtWG
import Certificates.Kernel.Sporadic.OddCore.SuzBtXG
import Certificates.Kernel.Sporadic.OddCore.SuzBtYG
import Certificates.Kernel.Sporadic.OddCore.SuzBtZG
public import Certificates.Certificate727301

public section

namespace CFSG.GF2Type.Smith1979W3

open CFSG.Sporadic.SuzRecog.SuzL34Cert CFSG.GF2Type.Smith1979W3.Cert690

theorem suzL34DataInput_holds :
    SuzL34DataInput :=
  suzL34DataInput_of CertificateChecks.KernelSpor.SuzBtCG.f1Prop CertificateChecks.KernelSpor.SuzBtZG.f1mProp CertificateChecks.KernelSpor.SuzBtLG.f2Prop CertificateChecks.KernelSpor.SuzBtOG.f3Prop CertificateChecks.KernelSpor.SuzBtTG.f4Prop CertificateChecks.KernelSpor.SuzBtFG.f5Prop CertificateChecks.KernelSpor.SuzBtVG.f6Prop CertificateChecks.KernelSpor.SuzBtBG.f6bProp
    CertificateChecks.KernelSpor.SuzBtQG.f7Prop CertificateChecks.KernelSpor.SuzBtWG.f8Prop CertificateChecks.KernelSpor.SuzBtYG.f9Prop CertificateChecks.KernelSpor.SuzBtXG.f11Prop

section Certs


theorem smith1979WidthThreeCharTwoKP_of_cert690 (hP : CensusPlusProp) (hM : CensusMinusProp)
    (hF : PGLFactsProp) (hPS : PGLSquareProp) (hA8 : A8SquareProp) :
    Smith1979WidthThreeCharTwoKP :=
  smith1979WidthThreeCharTwoKP_of_t1216 (t1216WidthThree_of_cert690 hP hM hF hPS hA8)
    suzL34DataInput_holds

end Certs

end CFSG.GF2Type.Smith1979W3
