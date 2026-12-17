module

public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.LinearAlgebra.DFinsupp
public import Mathlib.RingTheory.SimpleRing.Principal
public import Init.Core
public import Init.Data.Zero
public import Mathlib.Tactic.NormNum.Prime

/-!
# Supplementary lemmas for `Mathlib.LinearAlgebra.TensorProduct.Graded.External`

Lemmas about notions from `Mathlib.LinearAlgebra.TensorProduct.Graded.External` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

section

open scoped commutatorElement
variable {K : Type} [Field K]

theorem apply_sub_eq [CharP K 2] {E : Type} [AddCommGroup E] [Module K E]
    {T : E ≃ₗ[K] E} (hTT : T * T = 1) (f : E) : T (T f - f) = T f - f := by
  have hTf : T (T f) = f := by
    have := congrArg (fun S : E ≃ₗ[K] E => S f) hTT
    simpa using this
  have h2 : ∀ v : E, v + v = 0 := fun v => by
    rw [← two_smul K v, CharTwo.two_eq_zero, zero_smul]
  rw [map_sub, hTf]
  have e1 : f - T f - (T f - f) = (f + f) - (T f + T f) := by abel
  rw [h2 f, h2 (T f), sub_zero] at e1
  exact sub_eq_zero.mp e1

end

section

variable {F : Type*} [Field F]

set_option linter.unusedSectionVars false in
theorem sigma_pow_linearIndependent (σ : F ≃+* F) (r : ℕ) (hr : orderOf σ = r) :
    LinearIndependent F (fun i : Fin r => ((fun u : Fˣ => (σ ^ (i : ℕ)) (u : F)) : Fˣ → F)) := by
  have h := linearIndependent_monoidHom Fˣ F
  let φ : Fin r → (Fˣ →* F) := fun i => (σ ^ (i : ℕ)).toMonoidHom.comp (Units.coeHom F)
  have hφ : Function.Injective φ := by
    intro i j hij
    have h1 : ∀ u : Fˣ, (σ ^ (i : ℕ)) (u : F) = (σ ^ (j : ℕ)) (u : F) := by
      intro u
      exact DFunLike.congr_fun hij u
    have h2 : σ ^ (i : ℕ) = σ ^ (j : ℕ) := by
      ext x
      by_cases hx : x = 0
      · subst hx; simp
      · exact h1 (Units.mk0 x hx)
    have := pow_injOn_Iio_orderOf (x := σ) (by rw [hr]; exact i.2) (by rw [hr]; exact j.2) h2
    exact Fin.ext this
  exact h.comp φ hφ

end

section

theorem orderOf_finRotate_five : orderOf (finRotate 5) = 5 := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  exact orderOf_eq_prime (by decide) (by decide)

end

end CFSG
