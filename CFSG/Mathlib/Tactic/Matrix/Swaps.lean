module

public import Mathlib.LinearAlgebra.Matrix.Notation
public import Init.Core
public import Init.Data.Fin.Basic
public import Init.Data.Int.Basic
public import Init.Data.List.Basic
public import Init.Data.List.FinRange
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.Zero
public import Init.SimpLemmas

/-!
# Supplementary lemmas for `Mathlib.Tactic.Matrix.Swaps`

Lemmas about notions from `Mathlib.Tactic.Matrix.Swaps` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

section

open Matrix
variable {F : Type} [Field F]

theorem sMat_transpose : (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) F)ᵀ = !![0, -1; 1, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

end

section

theorem lwl_pair_comp {Λ Λ' : Type} [Fintype Λ] [Fintype Λ']
    (e : Λ ≃ Λ') {X : Matrix (Option Λ) (Option Λ) ℤ}
    {X' : Matrix (Option Λ') (Option Λ') ℤ}
    (hX : ∀ i j, X' (Option.map e i) (Option.map e j) = X i j)
    (c : Option Λ → ℤ) (ρ : Option Λ → ℤ) :
    (∑ i' : Option Λ', c ((Equiv.optionCongr e).symm i') *
        ∑ j' : Option Λ', X' i' j' * ρ ((Equiv.optionCongr e).symm j'))
      = ∑ i : Option Λ, c i * ∑ j : Option Λ, X i j * ρ j := by
  rw [← Equiv.sum_comp (Equiv.optionCongr e)
    (fun i' : Option Λ' => c ((Equiv.optionCongr e).symm i') *
      ∑ j' : Option Λ', X' i' j' * ρ ((Equiv.optionCongr e).symm j'))]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Equiv.symm_apply_apply]
  congr 1
  rw [← Equiv.sum_comp (Equiv.optionCongr e)
    (fun j' : Option Λ' =>
      X' (Equiv.optionCongr e i) j' * ρ ((Equiv.optionCongr e).symm j'))]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Equiv.symm_apply_apply, Equiv.optionCongr_apply, Equiv.optionCongr_apply, hX i j]

theorem mat3_congr {K : Type} {a₁₁ a₁₂ a₁₃ a₂₁ a₂₂ a₂₃ a₃₁ a₃₂ a₃₃ : K}
    {b₁₁ b₁₂ b₁₃ b₂₁ b₂₂ b₂₃ b₃₁ b₃₂ b₃₃ : K}
    (h₁₁ : a₁₁ = b₁₁) (h₁₂ : a₁₂ = b₁₂) (h₁₃ : a₁₃ = b₁₃) (h₂₁ : a₂₁ = b₂₁) (h₂₂ : a₂₂ = b₂₂)
    (h₂₃ : a₂₃ = b₂₃) (h₃₁ : a₃₁ = b₃₁) (h₃₂ : a₃₂ = b₃₂) (h₃₃ : a₃₃ = b₃₃) :
    (!![a₁₁, a₁₂, a₁₃; a₂₁, a₂₂, a₂₃; a₃₁, a₃₂, a₃₃] : Matrix (Fin 3) (Fin 3) K) =
      !![b₁₁, b₁₂, b₁₃; b₂₁, b₂₂, b₂₃; b₃₁, b₃₂, b₃₃] := by
  subst h₁₁ h₁₂ h₁₃ h₂₁ h₂₂ h₂₃ h₃₁ h₃₂ h₃₃
  rfl

section

open Matrix
variable {F : Type} [Field F]

theorem burnsideF48_E_transpose : (!![(0 : F), 0; 0, 1] : Matrix (Fin 2) (Fin 2) F)ᵀ = !![0, 0; 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem map_fin_two (σ : F ≃+* F) (a b c d : F) :
    (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) F).map σ = !![σ a, σ b; σ c, σ d] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

end

section

open Matrix
variable {K : Type} [Field K]

omit [Field K] in
theorem irrH_ext {x y z w x' y' z' w' : K} (h1 : x = x') (h2 : y = y') (h3 : z = z')
    (h4 : w = w') : (!![x, y; z, w] : Matrix (Fin 2) (Fin 2) K) = !![x', y'; z', w'] := by
  subst h1 h2 h3 h4
  rfl

end

end

end CFSG
