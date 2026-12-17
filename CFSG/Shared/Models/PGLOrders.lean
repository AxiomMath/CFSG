module

public import CFSG.Open.PGLModelDefs
import CFSG.Models.PGLOrders

namespace CFSG.PGLModel

public theorem card_projSp_two_eight : Nat.card (projSp 2 (GaloisField 2 3)) = 1056706560 := by
  rw [card_projSp_of_charTwo, GaloisField.card 2 3 (by norm_num)]
  decide

end CFSG.PGLModel

namespace CFSG.PGLModel

public theorem card_projSp_two_two : Nat.card (projSp 2 (GaloisField 2 1)) = 720 := by
  rw [card_projSp_of_charTwo, GaloisField.card 2 1 (by norm_num)]
  decide

end CFSG.PGLModel

namespace CFSG.PGLModel

public theorem card_projSp_three_two : Nat.card (projSp 3 (GaloisField 2 1)) = 1451520 := by
  rw [card_projSp_of_charTwo, GaloisField.card 2 1 (by norm_num)]
  decide

end CFSG.PGLModel
