module

public import CFSG.GH74.GLS.Bg.TwoGroups.Models

namespace CFSG.GH74.GLS.Stage1.Thm3.Sec8.Basic
open CFSG.GH74.GLS.Bg.TwoGroups

public theorem card_F4 : Nat.card F4 = 4 := by
  have := GaloisField.card 2 2 (by norm_num)
  simpa using this

end CFSG.GH74.GLS.Stage1.Thm3.Sec8.Basic
