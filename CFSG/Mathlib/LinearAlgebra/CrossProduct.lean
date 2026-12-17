module

public import Init.Classical
public import Init.Core
public import Init.Data.Zero
public import Mathlib.LinearAlgebra.CrossProduct

/-!
# Supplementary lemmas for `Mathlib.LinearAlgebra.CrossProduct`

Lemmas about notions from `Mathlib.LinearAlgebra.CrossProduct` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

section

open Module Matrix
variable {K : Type*} [Field K] [Finite K]

omit [Finite K] in
theorem exists_smul_eq_of_cross_eq_zero {u v : Fin 3 → K} (hu : u ≠ 0)
    (h : crossProduct u v = 0) : ∃ c : K, v = c • u := by
  by_contra hc
  push Not at hc
  have hli : LinearIndependent K ![u, v] := by
    rw [LinearIndependent.pair_iff' hu]
    intro a ha
    exact (hc a) ha.symm
  exact (crossProduct_ne_zero_iff_linearIndependent.mpr hli) h

end

end CFSG
