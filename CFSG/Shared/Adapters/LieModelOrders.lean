module

public import CFSG.LocalAnalysis.UniquenessCase.UC22Defs
import CFSG.Adapters.LieModelOrders
import CFSG.Timmesfeld.Orders.Distinct

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo.Inputs1719.Thm14_5
open CFSG.Open
open CFSG.LocalAnalysis.UniquenessCase.UC22
open CFSG.Blueprint (LieModel)

public theorem isL2_param_unique {X : Type} [Group X] [Finite X] {e f : ℕ} (he : IsL2 X e)
    (hf : IsL2 X f) : e = f := by
  have h1 := CFSG.Blueprint.LieModel.card_eq_lieOrd (by norm_num) he
  have h2 := CFSG.Blueprint.LieModel.card_eq_lieOrd (by norm_num) hf
  have he1 : 1 ≤ e := (CFSG.Blueprint.LieModel.admissible he).2.1
  have hf1 : 1 ≤ f := (CFSG.Blueprint.LieModel.admissible hf).2.1
  have p1 := CFSG.Timmesfeld.Orders.profile_ordA (n := 1) le_rfl he1
  have p2 := CFSG.Timmesfeld.Orders.profile_ordA (n := 1) le_rfl hf1
  have heq : ordA 1 (2 ^ e) = ordA 1 (2 ^ f) := h1.symm.trans h2
  rw [heq] at p1
  have := (p1.transfer p2).1
  simpa using this

end CFSG.LocalAnalysis.UniquenessCase.PartTwo.Inputs1719.Thm14_5
