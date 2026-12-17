module

public import CFSG.Open.StatedDefs
import CFSG.Adapters.ProjectiveSpecialLinear
import CFSG.LocalAnalysis.ComponentInitial.LinearFlagOrder

namespace CFSG.Quasithin.H13.Ch4
open CFSG.Open hiding StatedSL
open CFSG.Assembly.LowTwoRank
open scoped commutatorElement Pointwise

public theorem card_statedSL_three (F : Type) [Field F] [Fintype F] :
    Nat.card ↥(StatedSL 3 F) =
      Fintype.card F ^ 3 * ((Fintype.card F ^ 2 - 1) * (Fintype.card F ^ 3 - 1)) := by
  rw [← Nat.card_congr (specialLinearGroupEquivStatedSL 3 F).toEquiv,
    CFSG.LocalAnalysis.ComponentInitial.LinearFlag.card_SL_eq (by norm_num),
    Nat.card_eq_fintype_card]
  have : Finset.Icc 2 3 = {2, 3} := by decide
  rw [this, Finset.prod_pair (by norm_num)]

end CFSG.Quasithin.H13.Ch4
