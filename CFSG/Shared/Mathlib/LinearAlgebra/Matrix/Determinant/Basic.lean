module

public import Init.Data.Array.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace CFSG.RankThree.PartTwo.Sec21.FF79.GL33

public theorem ofFn_get! {n : ℕ} (f : Fin n → ℕ) (i : ℕ) (hi : i < n) :
    (Array.ofFn f)[i]! = f ⟨i, hi⟩ := by
  have hs : i < (Array.ofFn f).size := by rw [Array.size_ofFn]; exact hi
  rw [getElem!_pos (Array.ofFn f) i hs]
  exact Array.getElem_ofFn ..

end CFSG.RankThree.PartTwo.Sec21.FF79.GL33
