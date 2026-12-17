module

public import Init.Core
public import Init.Data.Fin.Basic
public import Init.Data.Nat.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.DFinsupp

/-!
# Supplementary lemmas for `Mathlib.LinearAlgebra.Basis.Flag`

Lemmas about notions from `Mathlib.LinearAlgebra.Basis.Flag` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem orth_exists_dual {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    {e₁ e₂ : V} (hind : LinearIndependent K ![e₁, e₂]) (a₁ a₂ : K) :
    ∃ φ : Module.Dual K V, φ e₁ = a₁ ∧ φ e₂ = a₂ := by
  obtain ⟨b, hb0, hb1⟩ : ∃ b : Module.Basis (Fin 2) K (Submodule.span K (Set.range ![e₁, e₂])),
      (b 0 : V) = e₁ ∧ (b 1 : V) = e₂ :=
    ⟨Module.Basis.span hind, Module.Basis.coe_span_apply hind 0,
      Module.Basis.coe_span_apply hind 1⟩
  obtain ⟨φ, hφ⟩ := LinearMap.exists_extend (b.constr K ![a₁, a₂])
  have key : ∀ w : Submodule.span K (Set.range ![e₁, e₂]),
      φ (w : V) = b.constr K ![a₁, a₂] w := by
    intro w
    rw [← hφ]
    rfl
  refine ⟨φ, ?_, ?_⟩
  · rw [← hb0, key, Module.Basis.constr_basis]
    rfl
  · rw [← hb1, key, Module.Basis.constr_basis]
    rfl

end CFSG
