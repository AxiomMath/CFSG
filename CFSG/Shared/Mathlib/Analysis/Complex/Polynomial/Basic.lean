module

public import CFSG.FeitThompson.Representations.ClassFunctionInnerProductNorms
import Mathlib.Analysis.Complex.Polynomial.Basic

namespace CFSG.FeitThompson

public theorem Irr.apply_one_eq_one_of_isMulCommutative {A : Type*} [Group A] [IsMulCommutative A]
    {θ : A → ℂ} (hθ : θ ∈ Irr A) : θ 1 = 1 := by
  obtain ⟨V, hirr, rfl⟩ := mem_Irr.1 hθ
  have hi : Representation.IsIrreducible V.ρ := hirr
  rw [FDRep.char_one, Representation.IsIrreducible.finrank_eq_one_of_isMulCommutative V.ρ]
  norm_num

end CFSG.FeitThompson
