module

public import CFSG.Assembly.LowTwoRankDefs
import Certificates.Kernel.TwoE6.InnerData
public import CFSG.LocalAnalysis.EvenSmallLie.TwoE6.Stroth23InnerDataInputs
public import CFSG.Monster.B.TwoA.Unitary.TwentyData

public section

namespace CFSG.EvenSmallLie.TwoE6.Stroth23Inner

open CFSG.Monster.B.TwoA.Unitary

theorem cycD_sigma : xorSel vecD 3112 = 6144 :=
  CertificateChecks.KernelTwoE6.cert3182.1

theorem cycD_gen0 : ∀ i < 21,
    CFSG.Monster.B.Co2.Native.actD 22 n6RowArr[0]! (vecD i) = xorSel vecD gen0D[i]! :=
  CertificateChecks.KernelTwoE6.cert3182.2.1

theorem RD_lt : ∀ j < 21, ∀ t < 22, (RD[j]!)[t]! < 2 ^ 22 :=
  CertificateChecks.KernelTwoE6.cert3182.2.2.1

theorem checkD_twist :
    ∀ n < 2 ^ 22, CFSG.Monster.B.Co2.Native.actD 22 SD n = 6144 →
    ∃ i < 21, xorSel (fun j => CFSG.Monster.B.Co2.Native.actD 22 RD[j]! n) gen0D[i]! ≠
      CFSG.Monster.B.Co2.Native.actD 22 n6RowArr[0]!
        (CFSG.Monster.B.Co2.Native.actD 22 RD[i]! n) :=
  CertificateChecks.KernelTwoE6.cert3182.2.2.2.1

theorem cycI_sigma : xorSel vecI 3989 = 6144 :=
  CertificateChecks.KernelTwoE6.cert3182.2.2.2.2.1

theorem cycI_gen0 : ∀ i < 21,
    CFSG.Monster.B.Co2.Native.actD 22 n6RowArr[0]! (vecI i) = xorSel vecI gen0I[i]! :=
  CertificateChecks.KernelTwoE6.cert3182.2.2.2.2.2.1

theorem RI_lt : ∀ j < 21, ∀ t < 22, (RI[j]!)[t]! < 2 ^ 22 :=
  CertificateChecks.KernelTwoE6.cert3182.2.2.2.2.2.2.1

theorem checkI_unique :
    ∀ n < 2 ^ 22, CFSG.Monster.B.Co2.Native.actD 22 SI n = 6144 →
    (∀ i < 21, xorSel (fun j => CFSG.Monster.B.Co2.Native.actD 22 RI[j]! n) gen0I[i]! =
      CFSG.Monster.B.Co2.Native.actD 22 n6RowArr[0]!
        (CFSG.Monster.B.Co2.Native.actD 22 RI[i]! n)) → n = 714762 :=
  CertificateChecks.KernelTwoE6.cert3182.2.2.2.2.2.2.2.2.1

theorem u20Basis_eq_xorSel :
    ∀ t < 20, xorSel vecI u20MaskI[t]! = u20Basis[t]! :=
  CertificateChecks.KernelTwoE6.cert3182.2.2.2.2.2.2.2.2.2

end CFSG.EvenSmallLie.TwoE6.Stroth23Inner
