module

public import CFSG.LocalAnalysis.GLTheoremA.CatB.H1017Fi23TwistMain
public import CFSG.LocalAnalysis.GLTheoremA.CatB.H1017TwistFi22
import Certificates.Kernel.Fi23Nt.GlueB
import Certificates.Kernel.Fi23Nt.GlueC
public import Certificates.Certificate101701

public section

namespace CFSG.LocalAnalysis.GLTheoremA.H1017


theorem i1017FiTwoThreeTwist_holds : I1017FiTwoThreeTwist :=
  Fi23Twist.i1017FiTwoThreeTwist_of_facts i1017FiTwoTwoTwist_holds CertificateChecks.KernelFi23Nt.factB_k
    CertificateChecks.KernelFi23Nt.factC_k

end CFSG.LocalAnalysis.GLTheoremA.H1017
