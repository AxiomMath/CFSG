module

public import Init.BinderNameHint
public import Init.Classical
public import Init.Core
public import Init.Data.Int.Basic
public import Init.Data.Zero
public import Init.SimpLemmas
public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring.RingNF

/-!
# Supplementary lemmas for `Mathlib.Algebra.Algebra.Basic`

Lemmas about notions from `Mathlib.Algebra.Algebra.Basic` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem eq_mulLeft_apply_one {k : Type} [Field k] (f : k →ₗ[k] k) :
    f = LinearMap.mulLeft k (f 1) := by
  refine LinearMap.ext fun s => ?_
  have := f.map_smul s 1
  simpa [mul_comm] using this

section

open Module
variable {E : Type*} [Field E] {W : Type*} [AddCommGroup W] [Module E W] {bar : E →+* E}

theorem exists_anisotropic_of_pairing (Hf : W →ₛₗ[bar] W →ₗ[E] E)
    (hsymm : ∀ a b, bar (Hf a b) = Hf b a) (hbar : ∃ s, bar s ≠ s) (R : Submodule E W)
    {w₀ w₁ : W} (h₀ : w₀ ∈ R) (h₁ : w₁ ∈ R) (hz : Hf w₀ w₁ ≠ 0) :
    ∃ w ∈ R, Hf w w ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have key : ∀ t : E, t + bar t = 0 := by
    intro t
    set z := Hf w₀ w₁ with hzdef
    have h00 := hcon w₀ h₀
    have h11 := hcon w₁ h₁
    have h10 : Hf w₁ w₀ = bar z := (hsymm w₀ w₁).symm
    have hc := hcon (w₀ + (t * z⁻¹) • w₁) (R.add_mem h₀ (R.smul_mem _ h₁))
    have hexp : Hf (w₀ + (t * z⁻¹) • w₁) (w₀ + (t * z⁻¹) • w₁) =
        t * z⁻¹ * z + bar (t * z⁻¹) * bar z := by
      simp only [map_add, LinearMap.add_apply, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul,
        RingHom.id_apply, h00, h11, h10]
      ring
    rw [hexp, ← map_mul, inv_mul_cancel_right₀ hz] at hc
    exact hc
  obtain ⟨s, hs⟩ := hbar
  have h2 : (1 : E) + 1 = 0 := by simpa using key 1
  apply hs
  linear_combination (key s) - s * h2

end

end CFSG
