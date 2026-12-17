module

public import CFSG.LocalAnalysis.ComponentClassification.CatalogueBHigherLinearAction
public import CFSG.LocalAnalysis.StandardType.GGInnerDiagBridgeTypeA
import CFSG.LocalAnalysis.ComponentInitial.LinearHigherAutomorphismData

namespace CFSG.StandardType.LinModel
open Matrix
open CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.LinearFlag
variable {m : ℕ} {F : Type} [Field F]

public theorem slConjugation_eq_conjSL (A : GL (Fin (m + 1)) F)
    (u : Matrix.SpecialLinearGroup (Fin (m + 1)) F) :
    CFSG.ComponentClassification.CatalogueBHigherLinearAction.slConjugation (m + 1) F A u =
      InnerDiagA.conjSL A u :=
  Subtype.ext (by rw [coe_slConjugation, InnerDiagA.coe_conjSL])

end CFSG.StandardType.LinModel

namespace CFSG.StandardType
open CFSG
open Matrix

public theorem conjSL_eq_slConjugation {m : ℕ} {K : Type} [Field K]
    (A : GL (Fin (m + 1)) K) (s : SpecialLinearGroup (Fin (m + 1)) K) :
    InnerDiagA.conjSL (m := m) (F := K) A s =
      CFSG.ComponentClassification.CatalogueBHigherLinearAction.slConjugation (m + 1) K A s := by
  apply Subtype.ext
  rw [InnerDiagA.coe_conjSL,
    CFSG.ComponentClassification.CatalogueBHigherLinearAction.slConjugation_matrix]

end CFSG.StandardType
