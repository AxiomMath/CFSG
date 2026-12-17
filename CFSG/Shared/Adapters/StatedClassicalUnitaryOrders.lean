module

public import CFSG.Open.PGLModelDefs
import CFSG.Adapters.StatedClassicalUnitaryOrders
import CFSG.Models.PGL

namespace CFSG.PGLModel
open CFSG.Open.StatedAPI

public theorem card_projSU_four_four : Nat.card (projSU 4 2 2) = 1018368000 :=
  card_of_statedClassicalModel_psu_four_four
    (statedClassicalModel_of_mulEquiv_projSU ⟨Nat.prime_two, by norm_num, by norm_num, by decide⟩
      (MulEquiv.refl _))

end CFSG.PGLModel

namespace CFSG.PGLModel
open CFSG.Open.StatedAPI

public theorem card_projSU_three_eight : Nat.card (projSU 3 2 3) = 5515776 :=
  card_of_statedClassicalModel_psu_three_eight
    (statedClassicalModel_of_mulEquiv_projSU ⟨Nat.prime_two, by norm_num, le_rfl, by decide⟩
      (MulEquiv.refl _))

end CFSG.PGLModel
