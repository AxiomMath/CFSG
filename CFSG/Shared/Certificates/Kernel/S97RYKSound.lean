module

public import CFSG.CGT.Timmesfeld75.ListWCMathieuData
import CFSG.Certificates.Kernel.S97RYKSound

namespace Certificates
open CFSG.CGT.Timmesfeld75.WCCheck

public theorem m22_mem (l : Int) :
    m22gens l ∈ [m22tA, m22tAi, m22tB, m22tBi, CFSG.Sporadic.Th.Native.idT 22] := by
  unfold m22gens
  split_ifs <;> simp

end Certificates
