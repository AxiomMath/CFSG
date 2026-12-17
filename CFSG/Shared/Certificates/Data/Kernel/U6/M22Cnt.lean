module

public import Certificates.Data.Kernel.Spor.Chain
public import Certificates.Data.Kernel.U6.M22Cnt

namespace CFSG.KC.U6.CountPf

public theorem pc22_eq (p q : Nat) :
    pc22 p q = CFSG.KC.Enum.pcomp 22 5 (CFSG.KS.mask 5) p q := by
  unfold pc22
  rw [KS.Ord.strictN_eqO, KS.Ord.strictN_eqO]
  rfl

end CFSG.KC.U6.CountPf
