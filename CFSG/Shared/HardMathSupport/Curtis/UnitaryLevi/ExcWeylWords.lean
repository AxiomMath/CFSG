module

public import CFSG.HardMathSupport.Curtis.UnitaryLevi.ExcWeylWords
import CFSG.LieType.Chevalley.WeylExchange

namespace CFSG.HardMathSupport.Curtis.NaturalModuleCensus.ExcCross
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Chevalley
open CFSG.HardMathSupport.Curtis.UnitaryLevi (Smat wordW wordW_append wordW_smul)
open scoped Matrix
set_option linter.unusedSectionVars false
variable {τ : Tag}

public theorem wordW_inv (l : List (Fin τ.rank)) : (wordW τ l)⁻¹ = wordW τ l.reverse := by
  induction l with
  | nil => simp [wordW]
  | cons a l ih =>
    have e1 : wordW τ (a :: l) = simple τ a * wordW τ l := by simp [wordW]
    have e2 : wordW τ [a] = simple τ a := by simp [wordW]
    rw [e1, mul_inv_rev, ih, simple_inv, List.reverse_cons, wordW_append, e2]

end CFSG.HardMathSupport.Curtis.NaturalModuleCensus.ExcCross
