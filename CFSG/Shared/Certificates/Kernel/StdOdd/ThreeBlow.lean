module

public import CFSG.Monster.Existence.StdOdd.Cert.SylowThreeData
public import Certificates.Data.Kernel.Misc.E6StdThree
import CFSG.Certificates.Kernel.Common.Harness
import CFSG.Monster.Existence.StdOdd.P5
import Certificates.Kernel.StdOdd.ThreeBlow

namespace CFSG.KD.StdOdd.SylowThree
open CFSG.KC.Misc
open CFSG.KC.LQT.P
open CFSG.KC.Misc.E6Std
open CFSG.Monster.Existence.StdOdd
open CFSG.Monster.Existence.StdOdd.Cert
set_option maxRecDepth 100000

public theorem gam : allN 72 (fun j => Nat.blt (nthV gamTable j) 72) = true := by quickRfl

end CFSG.KD.StdOdd.SylowThree

namespace CFSG.KD.StdOdd.SylowThree
open CFSG.KC.Misc
open CFSG.KC.LQT.P
open CFSG.KC.Misc.E6Std
open CFSG.Monster.Existence.StdOdd
open CFSG.Monster.Existence.StdOdd.Cert
set_option maxRecDepth 100000

public theorem eLt : allN 5 (fun j => ltW (eWord j)) = true := by quickRfl

end CFSG.KD.StdOdd.SylowThree
