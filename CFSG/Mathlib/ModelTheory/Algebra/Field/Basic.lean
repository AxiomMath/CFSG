module

public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import Init.Core
public import Init.Data.Fin.Basic
public import Init.Data.Nat.Basic
public import Init.Data.Zero

/-!
# Supplementary lemmas for `Mathlib.ModelTheory.Algebra.Field.Basic`

Lemmas about notions from `Mathlib.ModelTheory.Algebra.Field.Basic` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

section

open Matrix
variable {F : Type} [Field F]

theorem dZero_entries_ne {τ : F} (hτ : τ ^ 3 = 1) (hτ1 : τ ≠ 1) {i j : Fin 3} (hij : i ≠ j) :
    (![τ, τ ^ 2, 1] : Fin 3 → F) i ≠ ![τ, τ ^ 2, 1] j := by
  have hτ0 : τ ≠ 0 := by
    rintro rfl
    norm_num at hτ
  have h2 : τ ^ 2 ≠ 1 := by
    intro h
    apply hτ1
    calc τ = τ ^ 3 * (τ ^ 2)⁻¹ := by field_simp
      _ = 1 := by rw [hτ, h, inv_one, one_mul]
  have h12 : τ ≠ τ ^ 2 := by
    intro h
    apply hτ1
    have : τ * τ = τ * 1 := by rw [mul_one, ← pow_two]; exact h.symm
    exact mul_left_cancel₀ hτ0 this
  fin_cases i <;> fin_cases j <;>
    simp [h12, h12.symm, h2, hτ1, Ne.symm h2, Ne.symm hτ1] at hij ⊢

end

section

open Matrix
variable {K : Type*} [Field K]

theorem vec_zero_two : (![0, 0] : Fin 2 → K) = 0 := by
  ext i
  fin_cases i <;> rfl

end

section

open Matrix
variable {K : Type} [Field K]

theorem tau_entries_ne {τ : K} (hτ : τ ^ 3 = 1) (hτ1 : τ ≠ 1) (i j : Fin 3) (hij : i ≠ j) :
    (![τ, τ ^ 2, 1] : Fin 3 → K) i ≠ ![τ, τ ^ 2, 1] j := by
  have hτ0 : τ ≠ 0 := by
    rintro rfl
    simp at hτ
  have hτ2 : τ ^ 2 ≠ 1 := by
    intro h
    apply hτ1
    calc τ = τ ^ 3 / τ ^ 2 := by field_simp
      _ = 1 := by rw [hτ, h, div_one]
  have hττ2 : τ ≠ τ ^ 2 := by
    intro h
    apply hτ1
    have : τ * τ = τ * 1 := by rw [← sq, ← h, mul_one]
    exact mul_left_cancel₀ hτ0 this
  fin_cases i <;> fin_cases j <;>
    first
      | exact absurd rfl hij
      | simp [hτ1, hτ2, hττ2, Ne.symm hτ1, Ne.symm hτ2, Ne.symm hττ2]

theorem vec_diagTau_eq (τ : K) : (![τ, τ ^ 2, 1] : Fin 3 → K) = fun i => τ ^ ((![1, 2, 0] :
    Fin 3 → ℕ) i) := by
  funext i
  fin_cases i <;> simp

end

section

open Matrix
variable {k : Type*} [Field k]

theorem e₁_ne_zero : (![1, 0] : Fin 2 → k) ≠ 0 := fun h => by simpa using congrFun h 0

end

section

section

open Matrix
variable {k : Type*} [Field k]

theorem e1_ne_zero : (![0, 1] : Fin 2 → k) ≠ 0 := fun h => by simpa using congrFun h 1

end

end

end CFSG
