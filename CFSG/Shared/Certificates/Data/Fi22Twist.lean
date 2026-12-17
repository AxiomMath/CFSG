module

public import CFSG.Sporadic.FischerOddCore.Fi24R2Data
public import Certificates.Data.Fi22Twist
public import Certificates.Data.Fi24Rank.Common

namespace CertificateChecks.KernelFi22Rank.Q2
open CFSG.LocalAnalysis.GLTheoremA.H1017.Fi22TwistNative

public theorem rowsOf_same (m : Nat) (a : Array Nat) :
    rowsOf m a = CFSG.LocalAnalysis.GLTheoremA.H1017.Fi24RankNative.rowsOf m a := rfl

end CertificateChecks.KernelFi22Rank.Q2

namespace CertificateChecks.KernelFi22Rank.Q2
open CFSG.LocalAnalysis.GLTheoremA.H1017.Fi22TwistNative

public theorem hexNums_same (d : Nat) (s : String) :
    hexNums d s = CFSG.Sporadic.FischerOddCore.hexNums d s := rfl

end CertificateChecks.KernelFi22Rank.Q2
