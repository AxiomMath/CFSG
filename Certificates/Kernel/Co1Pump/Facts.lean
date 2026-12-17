module

public import Certificates.Kernel.Co1Pump.Glue
public import Certificates.Kernel.Co1Pump.GlueFix
public import CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Co1ThreeDefs
public import CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Co1SevenBase
public import CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Co1FiveBase
public import CFSG.Sporadic.Co1Block.Perm
public import Certificates.Data.CFSGNative.Timmesfeld.Co1Leaf
public import Certificates.Certificate2133
public import Certificates.Certificate2135
public import Certificates.Certificate2147
public import Certificates.Certificate2148
public import Certificates.Certificate13665
public import Certificates.Certificate13697
public import Certificates.Certificate13698

public section

namespace CertificateChecks.KernelCo1Pump

open CFSG.KC.Co1Pairs

theorem expVecs_eq : Timmesfeld.Co1Leaf.expVecs 3 6 = (List.range 729).map dig3 := by
  decide +kernel

theorem dig3_eq {k : ℕ} (hk : k < 729) : (Timmesfeld.Co1Leaf.expVecs 3 6).getD k [] = dig3 k := by
  rw [expVecs_eq, List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map,
    List.getElem_range]

end CertificateChecks.KernelCo1Pump

end
