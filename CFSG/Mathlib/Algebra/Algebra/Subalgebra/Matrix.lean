module

public import Init.Core
public import Init.Data.Function
public import Init.Data.Zero
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Data.Matrix.Basic

/-!
# Supplementary lemmas for `Mathlib.Algebra.Algebra.Subalgebra.Matrix`

Lemmas about notions from `Mathlib.Algebra.Algebra.Subalgebra.Matrix` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

lemma blockField_inv {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F]
    {A : Subalgebra F (Matrix ι ι F)} {e : Matrix ι ι F}
    {K : Type} [Field K] [Algebra F K] (π : A →ₐ[F] K)
    (hπs : Function.Surjective π) (hπk : ∀ a, π a = 0 ↔ (a : Matrix ι ι F) * e = 0) :
    ∀ x ∈ A, x * e ≠ 0 → ∃ y ∈ A, y * x * e = e := by
  intro x hx hxne
  have hπx : π ⟨x, hx⟩ ≠ 0 := fun h0 => hxne ((hπk ⟨x, hx⟩).mp h0)
  obtain ⟨z, hz⟩ := hπs ((π ⟨x, hx⟩)⁻¹)
  refine ⟨(z : Matrix ι ι F), z.2, ?_⟩
  have hzx : π (z * ⟨x, hx⟩) = 1 := by rw [map_mul, hz, inv_mul_cancel₀ hπx]
  have h1 : π (z * ⟨x, hx⟩ - 1) = 0 := by rw [map_sub, hzx, map_one, sub_self]
  have h2 := (hπk (z * ⟨x, hx⟩ - 1)).mp h1
  have h3 : ((z : Matrix ι ι F) * x - 1) * e = 0 := by simpa using h2
  rw [sub_mul, Matrix.one_mul] at h3
  exact sub_eq_zero.mp h3

lemma feomeg_mem_block {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F]
    (A : Subalgebra F (Matrix ι ι F)) (x e : Matrix ι ι F) :
    x ∈ (Subalgebra.toSubmodule A).map (LinearMap.mulRight F e) ↔ ∃ a ∈ A, a * e = x := by
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨a, ha, hfa⟩
    exact ⟨a, (Subalgebra.mem_toSubmodule A).mp ha, by rwa [LinearMap.mulRight_apply] at hfa⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a, (Subalgebra.mem_toSubmodule A).mpr ha, by rw [LinearMap.mulRight_apply]⟩

end CFSG
