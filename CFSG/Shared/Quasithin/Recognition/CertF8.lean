module

public import CFSG.Quasithin.Recognition.CertF8

namespace CFSG.GH74.KGroups.L28
open CFSG.Quasithin

public theorem card_GF8 : Nat.card GF8 = 2 ^ 3 := by
  rw [Nat.card_eq_fintype_card]
  decide

end CFSG.GH74.KGroups.L28
