module

public import CFSG.Open.Catalog
public import CFSG.ThirdParty.QiuzhenCFSG.Theory.Comparator.Defs

public section

namespace CFSG.Models

theorem benderPSU3Model_eq_psu3 (n : ℕ) :
    CFSG.Theory.Comparator.PSU3Model n = CFSG.Open.PSU3 2 n :=
  rfl

end CFSG.Models
