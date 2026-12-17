module

public import Init.Core
public import Init.Data.Zero
public import Init.SimpLemmas
public import Mathlib.LinearAlgebra.SymplecticGroup

/-!
# Supplementary lemmas for `Mathlib.LinearAlgebra.SymplecticGroup`

Lemmas about notions from `Mathlib.LinearAlgebra.SymplecticGroup` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

lemma psp_Jm_eq_J (n : ℕ) (F : Type) [Field F] [CharP F 2] :
    (Matrix.fromBlocks 0 1 (-1) 0 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F) =
      Matrix.J (Fin n) F := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [Matrix.J, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, CharTwo.neg_eq]

end CFSG
