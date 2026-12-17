module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

/-!
# Supplementary lemmas for `Mathlib.LinearAlgebra.BilinearForm.Orthogonal`

Lemmas about notions from `Mathlib.LinearAlgebra.BilinearForm.Orthogonal` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem bilin_orthogonal_sup_eq_inf {K E : Type} [Field K] [AddCommGroup E] [Module K E]
    (B : LinearMap.BilinForm K E) (U W : Submodule K E) :
    B.orthogonal (U ⊔ W) = B.orthogonal U ⊓ B.orthogonal W := by
  ext e
  constructor
  · intro h
    exact ⟨fun u hu => h u (Submodule.mem_sup_left hu),
      fun w hw => h w (Submodule.mem_sup_right hw)⟩
  · rintro ⟨h1, h2⟩ x hx
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
    rw [map_add, LinearMap.add_apply, h1 y hy, h2 z hz, add_zero]

section

open Module
variable {Y : Type*} [AddCommGroup Y] [Module (ZMod 2) Y]

theorem orthogonal_sup_eq (b : LinearMap.BilinForm (ZMod 2) Y) (Z₁ Z₂ : Submodule (ZMod 2) Y) :
    b.orthogonal (Z₁ ⊔ Z₂) = b.orthogonal Z₁ ⊓ b.orthogonal Z₂ := by
  refine le_antisymm (le_inf (LinearMap.BilinForm.orthogonal_le le_sup_left)
    (LinearMap.BilinForm.orthogonal_le le_sup_right)) ?_
  rintro m ⟨h₁, h₂⟩ n hn
  obtain ⟨n₁, hn₁, n₂, hn₂, rfl⟩ := Submodule.mem_sup.mp hn
  rw [LinearMap.BilinForm.add_left, h₁ n₁ hn₁, h₂ n₂ hn₂, add_zero]

end

end CFSG
