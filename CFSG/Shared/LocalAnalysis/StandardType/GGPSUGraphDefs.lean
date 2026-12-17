module

public import CFSG.LocalAnalysis.StandardType.GGPSUGraphDefs
import CFSG.LocalAnalysis.StandardType.ClassicalPosition.GeoAdj

namespace CFSG.StandardType
open CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.UnitaryHigher

public lemma psuC1_dag_B {f n : ℕ} {K : Type} [Field K] [Finite K] [CharP K 2]
    {h : UnitaryFieldData 2 f K} {X B : GL (Fin n) K} (S : PSUGraphSetting h n X B) :
    psuDag h (B : Matrix (Fin n) (Fin n) K) =
      ((B⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) := by
  have hJ : IsUnit (psuJ n K) := (AutPSU.gramJ n).isUnit
  have hG : IsUnit (psuJ n K).det :=
    (Matrix.isUnit_iff_isUnit_det (psuJ n K)).mp hJ
  exact CFSG.StandardType.ClassicalPosition.Geo.formAdj_eq_inv_of_isometry h.bar hG B
    ((mem_primeFormUnitary).mp S.B_mem)

end CFSG.StandardType
