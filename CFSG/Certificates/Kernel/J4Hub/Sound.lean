module

public import CFSG.Certificates.Kernel.J4Hub.RegSound
public import CFSG.Certificates.Kernel.J4Hub.PcSound
public import CFSG.Certificates.Kernel.J4Hub.FlagSound
public import CFSG.Certificates.Kernel.J4Hub.FixedSound
public import CFSG.Certificates.Kernel.J4Hub.BfsSound
public import CFSG.Certificates.Kernel.J4Hub.PrimSubSound

public section

namespace CFSG.KS.J4Hub

open CFSG.KC.Ord CFSG.KS.Ord Matrix

variable {p d w S T L H CM RM ONE LV HV nb : Nat}


theorem primSub_sound {sizes n N : Nat} (h : CFSG.KC.Fam.primSub sizes n N = true) :
    ∀ mask < 2 ^ n, mask ≠ 0 → mask ≠ 2 ^ n - 1 → ¬ CFSG.KC.Fam.subSize sizes mask n ∣ N :=
  primSub_sound' h

end CFSG.KS.J4Hub

end
