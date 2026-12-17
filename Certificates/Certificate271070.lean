module

public import Certificates.Data.S5Mod
import all Certificates.Data.S5Mod

public section

open CFSG.CGT.PushingUpLit.SolK

namespace Certificates

public theorem s5_mod_check : S5ModCheck := by
  unfold S5ModCheck
  decide +kernel

end Certificates
