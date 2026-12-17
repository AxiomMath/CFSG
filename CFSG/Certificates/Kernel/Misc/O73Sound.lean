module

public import Certificates.Data.Kernel.Misc.O73
public import CFSG.Certificates.Kernel.Misc.O73Defs
import CFSG.Certificates.Kernel.Spor.PK.O73

public section

namespace CFSG.KC.Misc.O73

open CFSG.LieType.Multipliers.O73 CFSG.YGroups CFSG.YGroups.ModelNative CFSG.Monster.B.Co2.Native
  Matrix

theorem vecs_eq : vecs = vecsG vecList := rfl
theorem tTabs_eq : tTabs = tTabsG vecList := rfl
theorem rTabs_eq : rTabs = rTabsG vecList := rfl

end CFSG.KC.Misc.O73

end
