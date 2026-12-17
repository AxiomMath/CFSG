module

public import CFSG.Certificates.Kernel.LocalCompCubSound
public import Certificates.Data.Kernel.OpsF2K

namespace CFSG.KC.OpsF2K

public theorem expOK_eq_cub : expOK = CFSG.KC.LocalComp.Cub.expOK := by
  funext op
  cases op <;> rfl

end CFSG.KC.OpsF2K

namespace CFSG.KC.OpsF2K

public theorem stepK_eq_cub (d : Nat) : stepK d = CFSG.KC.LocalComp.Cub.stepK d := by
  funext R op
  cases op <;> rfl

end CFSG.KC.OpsF2K
