module

public import Init.Core
public import Init.Data.Zero
public import Mathlib.RingTheory.Trace.Basic

/-!
# Supplementary lemmas for `Mathlib.RingTheory.Trace.Basic`

Lemmas about notions from `Mathlib.RingTheory.Trace.Basic` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

lemma ttAux_trace_ext {K A : Type} [Field K] [Field A] [Algebra K A]
    [FiniteDimensional K A] [Algebra.IsSeparable K A] {z z' : A}
    (h : ∀ c : A, Algebra.trace K A (c * z) = Algebra.trace K A (c * z')) : z = z' := by
  have hzero : ∀ c : A, Algebra.trace K A (c * (z - z')) = 0 := by
    intro c
    rw [mul_sub, map_sub, h c, sub_self]
  have hz : z - z' = 0 := by
    let D : A ≃ₗ[K] Module.Dual K A :=
      (Algebra.traceForm K A).toDual (traceForm_nondegenerate K A)
    have hD : D (z - z') = 0 := by
      ext c
      rw [LinearMap.BilinForm.toDual_def, Algebra.traceForm_apply, mul_comm]
      exact hzero c
    exact D.injective (by rw [hD, map_zero])
  exact sub_eq_zero.mp hz

end CFSG

end

namespace CFSG.StandardType

public lemma pslBTg4_H_preserved {K F V : Type} [Field K] [Field F] [Algebra K F]
    [FiniteDimensional K F] [Algebra.IsSeparable K F] [AddCommGroup V] [Module F V]
    (τ : F ≃+* F) (hK : V → V → K) (H : V → V → F)
    (htrace : ∀ x y, hK x y = Algebra.trace K F (H x y))
    (hHsmulL : ∀ (a : F) x y, H (a • x) y = τ a * H x y)
    (hHsmulR : ∀ (a : F) x y, H x (a • y) = a * H x y)
    (hKF : ∀ (a : F) x y, hK (a • x) y = hK x (τ a • y))
    (g : V ≃ₗ[F] V) (hpres : ∀ x y, hK (g x) (g y) = hK x y) :
    ∀ x y, H (g x) (g y) = H x y := by
  intro x y
  apply ttAux_trace_ext (K := K) (A := F)
  intro c
  obtain ⟨a, rfl⟩ := τ.surjective c
  calc Algebra.trace K F (τ a * H (g x) (g y))
      = Algebra.trace K F (H (a • g x) (g y)) := by rw [hHsmulL]
    _ = hK (a • g x) (g y) := (htrace (a • g x) (g y)).symm
    _ = hK (g (a • x)) (g y) := by rw [map_smul]
    _ = hK (a • x) y := hpres (a • x) y
    _ = hK x (τ a • y) := hKF a x y
    _ = Algebra.trace K F (H x (τ a • y)) := htrace x (τ a • y)
    _ = Algebra.trace K F (τ a * H x y) := by rw [hHsmulR]

end CFSG.StandardType
