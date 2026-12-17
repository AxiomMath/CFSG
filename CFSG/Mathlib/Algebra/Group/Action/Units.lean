module

public import Mathlib.Algebra.Group.Action.Basic
public import Init.Core
public import Init.Data.Zero

/-!
# Supplementary lemmas for `Mathlib.Algebra.Group.Action.Units`

Lemmas about notions from `Mathlib.Algebra.Group.Action.Units` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

section

open MulAction
variable {X : Type*} [Group X] {Ω : Type*} [MulAction X Ω]

theorem conj_smul_eq_self_iff {x : X} {α : Ω} (hx : ∀ ω, x • ω = ω ↔ ω = α) (g : X) (ω : Ω) :
    (g * x * g⁻¹) • ω = ω ↔ ω = g • α := by
  rw [mul_smul, mul_smul, smul_eq_iff_eq_inv_smul, hx, inv_smul_eq_iff]

end

section

theorem burnsideJ55_faithful {G Ω : Type} [Group G] [MulAction G Ω]
    (h : ∀ g : G, (∀ ω : Ω, g • ω = ω) → g = 1) : FaithfulSMul G Ω := by
  refine ⟨fun {m₁ m₂} hm => ?_⟩
  have h1 : m₁⁻¹ * m₂ = 1 := by
    apply h
    intro ω
    rw [mul_smul, ← hm ω, inv_smul_smul]
  exact inv_mul_eq_one.mp h1

section

variable {W : Type*} [Group W] {X : Type*} [MulAction W X]

theorem smul_eq_of_inv_mul_smul_eq_self {a b : W} {v : X}
    (h : (a⁻¹ * b) • v = v) : b • v = a • v := by
  calc b • v = (a * (a⁻¹ * b)) • v := by rw [mul_inv_cancel_left]
    _ = a • (a⁻¹ * b) • v := by rw [mul_smul]
    _ = a • v := by rw [h]

end

end

end CFSG
