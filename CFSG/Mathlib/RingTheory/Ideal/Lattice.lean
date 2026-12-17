module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.LinearAlgebra.Span.Defs
public import Init.Core
public import Mathlib.LinearAlgebra.DFinsupp

/-!
# Supplementary lemmas for `Mathlib.RingTheory.Ideal.Lattice`

Lemmas about notions from `Mathlib.RingTheory.Ideal.Lattice` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

section

open Module
variable {K : Type*} [Field K] {N : Type*} [AddCommGroup N] [Module K N] {π₀ : Submodule K N} {π₀' : Submodule K N} (h : IsCompl π₀ π₀')

include h in
theorem exists_add_eq_of_isCompl (v : N) : ∃ x ∈ π₀, ∃ y ∈ π₀', x + y = v := by
  have : v ∈ π₀ ⊔ π₀' := by rw [h.sup_eq_top]; trivial
  exact Submodule.mem_sup.mp this

end

section

open Module
variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V]

theorem exists_decomp_of_isCompl {W W' : Submodule K V} (hc : IsCompl W W') (x : V) :
    ∃ u ∈ W, ∃ w ∈ W', u + w = x :=
  Submodule.mem_sup.mp (hc.sup_eq_top ▸ Submodule.mem_top)

end

section

section

variable {K : Type*} {V : Type*} [Field K] [AddCommGroup V] [Module K V] {P : Submodule K V} {W : Submodule K V} (hPW : IsCompl P W)

include hPW in
theorem exists_add_of_isCompl (v : V) : ∃ p ∈ P, ∃ w ∈ W, p + w = v := by
  have : v ∈ P ⊔ W := by rw [hPW.sup_eq_top]; trivial
  exact Submodule.mem_sup.mp this

end

section

variable {K : Type} {V : Type} [Field K] [AddCommGroup V] [Module K V]

theorem a2l_finite_linearEquiv [Finite V] : Finite (V ≃ₗ[K] V) :=
  Finite.of_injective (fun g : V ≃ₗ[K] V => (g : V → V)) DFunLike.coe_injective

end

end

end CFSG
