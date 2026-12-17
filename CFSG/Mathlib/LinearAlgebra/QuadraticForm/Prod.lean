module

public import Init.SimpLemmas
public import Mathlib.LinearAlgebra.QuadraticForm.Prod

/-!
# Supplementary lemmas for `Mathlib.LinearAlgebra.QuadraticForm.Prod`

Lemmas about notions from `Mathlib.LinearAlgebra.QuadraticForm.Prod` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem qtwoDB44_s2_polar_pi {K : Type} [Field K] {ι : Type} [Fintype ι]
    {V : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
    (Q : ∀ i, QuadraticForm K (V i)) (x y : ∀ i, V i) :
    QuadraticMap.polar (QuadraticMap.pi Q) x y = ∑ i, QuadraticMap.polar (Q i) (x i) (y i) := by
  simp [QuadraticMap.polar, QuadraticMap.pi_apply, Finset.sum_sub_distrib]

end CFSG
