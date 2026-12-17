module

public import Certificates.Data.Kernel.Misc.KGrp
import CFSG.Certificates.Kernel.LocalQTPermSound

namespace CertificateChecks.KernelMisc.U33K
open CFSG.KC.Misc.KG
open CFSG.KC.LQT.P
set_option maxRecDepth 400000

public theorem uaIsOneMul (n a b : Nat) (hn : n ≤ 32) :
    isOne n (mul n a b) = allN n fun i => Nat.beq (img a (img b i)) i :=
  uaBeqOfFn (fun _ _ => CFSG.KC.LQT.M.GrpP.img_lt32 _ _) (fun _ hi => lt_of_lt_of_le hi hn)

end CertificateChecks.KernelMisc.U33K
