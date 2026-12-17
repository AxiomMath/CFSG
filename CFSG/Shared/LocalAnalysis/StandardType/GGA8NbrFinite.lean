module

public import CFSG.LocalAnalysis.StandardType.GGA8NbrFinite
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum.Prime

namespace CFSG.StandardType.A8Coord
open CFSG.StandardType
open Matrix

public lemma a8g_vecMul_a8Dscal (a u : ZMod 7) (hu : u ≠ 0) :
    vecMul ![a, u, u, u] (a8Dscal u⁻¹) = ![a, 1, 1, 1] := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  funext j
  fin_cases j <;> simp [a8Dscal, Matrix.vecMul, dotProduct, Matrix.diagonal]
  all_goals exact mul_inv_cancel₀ hu

end CFSG.StandardType.A8Coord
