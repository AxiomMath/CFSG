module

public import CFSG.Sporadic.FischerOddCore.Fi24R2Data
public import Certificates.Data.Fi24Rank.Common

namespace CertificateChecks.KernelFi22Rk.A
open CFSG.LocalAnalysis.GLTheoremA.H1017.Fi24RankNative

public theorem hexNums_same (d : Nat) (s : String) :
    hexNums d s = CFSG.Sporadic.FischerOddCore.hexNums d s := rfl

end CertificateChecks.KernelFi22Rk.A
