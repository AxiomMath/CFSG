module

public import Mathlib.LinearAlgebra.DFinsupp

/-!
# Supplementary lemmas for `Mathlib.Algebra.Category.ModuleCat.Semi`

Lemmas about notions from `Mathlib.Algebra.Category.ModuleCat.Semi` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

section

open scoped commutatorElement
variable {K : Type} [Field K] {d : ℕ}

omit [Field K] in
theorem finite_linearEquiv {K : Type} [Field K] [Finite K] {d : ℕ} :
    Finite ((Fin d → K) ≃ₗ[K] (Fin d → K)) :=
  Finite.of_injective (fun e : (Fin d → K) ≃ₗ[K] (Fin d → K) => (e : (Fin d → K) → (Fin d → K)))
    DFunLike.coe_injective

end

end CFSG
