module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.LinearAlgebra.BilinearMap

/-!
# Supplementary lemmas for `Mathlib.LinearAlgebra.Multilinear.TensorProduct`

Lemmas about notions from `Mathlib.LinearAlgebra.Multilinear.TensorProduct` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

section

open Module
variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V] {B : LinearMap.BilinForm K V} {m : ℕ} {b : Fin m → V} {d : Fin m → V}

theorem bilin_left_sum (hbb : ∀ i j, B (b i) (b j) = 0)
    (hbd : ∀ i j, B (b i) (d j) = if i = j then 1 else 0) (c : Fin m ⊕ Fin m → K) (i : Fin m) :
    B (b i) (∑ a, c a • Sum.elim b d a) = c (Sum.inr i) := by
  simp [map_sum, Fintype.sum_sum_type, hbb, hbd]

end

end CFSG
