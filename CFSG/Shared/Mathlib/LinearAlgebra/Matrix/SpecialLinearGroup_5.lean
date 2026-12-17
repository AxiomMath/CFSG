module

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.RingTheory.LocalRing.Basic

namespace CFSG.Quasithin.H13.NQCore.L3Odd
open Matrix
open scoped MatrixGroups
variable {K : Type} [Field K]

public theorem nontrivial_sl2 : Nontrivial SL(2, K) := by
  refine ⟨⟨SpecialLinearGroup.transvection (show (0 : Fin 2) ≠ 1 by decide) 1, 1, fun h => ?_⟩⟩
  have := congrArg (fun x : SL(2, K) => (x : Matrix (Fin 2) (Fin 2) K) 0 1) h
  simp [SpecialLinearGroup.transvection_coe] at this

end CFSG.Quasithin.H13.NQCore.L3Odd
