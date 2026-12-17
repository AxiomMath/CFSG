module

public import Init.Classical
public import Init.Core
public import Init.Data.Zero
public import Init.SimpLemmas
public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.LinearAlgebra.Span.Defs

/-!
# Supplementary lemmas for `Mathlib.Algebra.Module.LinearMap.DivisionRing`

Lemmas about notions from `Mathlib.Algebra.Module.LinearMap.DivisionRing` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem hdRo7SUPInvAux_le_span_singleton {F : Type} [Field F] {M : Type}
    [AddCommGroup M] [Module F M] (x : M) (W : Submodule F M)
    (h : W ≤ Submodule.span F {x}) : W = ⊥ ∨ W = Submodule.span F {x} := by
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  · right
    apply le_antisymm h
    have hnz : ∃ w ∈ W, w ≠ 0 := by
      by_contra hc
      apply hbot
      rw [Submodule.eq_bot_iff]
      intro y hy
      by_contra hy0
      exact hc ⟨y, hy, hy0⟩
    obtain ⟨w, hwW, hw0⟩ := hnz
    obtain ⟨cc, hcc⟩ := (Submodule.mem_span_singleton).mp (h hwW)
    have hc0 : cc ≠ 0 := by
      intro h0; rw [h0, zero_smul] at hcc; exact hw0 hcc.symm
    rw [Submodule.span_le]
    rintro y hy
    simp only [Set.mem_singleton_iff] at hy
    subst hy
    have hmem : cc⁻¹ • w ∈ W := W.smul_mem _ hwW
    rwa [← hcc, inv_smul_smul₀ hc0] at hmem

section

open Module Submodule
variable {K : Type} [Field K]

theorem commute_of_mem_span {V : Type*} [AddCommGroup V] [Module K V]
    {S : Set (V →ₗ[K] V)}
    (hS : ∀ x ∈ S, ∀ y ∈ S, Commute x y) {y z : V →ₗ[K] V} (hy : y ∈ span K S)
    (hz : z ∈ span K S) : Commute y z := by
  induction hy using Submodule.span_induction with
  | mem x hx =>
    induction hz using Submodule.span_induction with
    | mem w hw => exact hS x hx w hw
    | zero => exact Commute.zero_right _
    | add a c _ _ ha hc => exact ha.add_right hc
    | smul r a _ ha => exact ha.smul_right r
  | zero => exact Commute.zero_left _
  | add a c _ _ ha hc => exact ha.add_left hc
  | smul r a _ ha => exact ha.smul_left r

end

section

open Subgroup
variable {K : Type} [Field K]

lemma mem_span_three {V : Type} [AddCommGroup V] [Module K V] (v e g x : V)
    (h : x ∈ Submodule.span K ({v, e, g} : Set V)) :
    ∃ α β γ : K, x = α • v + β • e + γ • g := by
  rw [show ({v, e, g} : Set V) = insert v (insert e {g}) by simp] at h
  rw [Submodule.mem_span_insert] at h
  obtain ⟨α, z, hz, rfl⟩ := h
  rw [Submodule.mem_span_insert] at hz
  obtain ⟨β, w, hw, rfl⟩ := hz
  rw [Submodule.mem_span_singleton] at hw
  obtain ⟨γ, rfl⟩ := hw
  exact ⟨α, β, γ, by rw [add_assoc]⟩

end

section

variable {F : Type} [Field F] {V : Type} [AddCommGroup V] [Module F V]

theorem eq_zero_of_smul_eq_smul {x y : V} (hy : y ∉ Submodule.span F {x}) {p q : F}
    (h : p • y = q • x) : p = 0 := by
  by_contra hp
  apply hy
  have : y = (p⁻¹ * q) • x := by
    rw [mul_smul, ← h, smul_smul, inv_mul_cancel₀ hp, one_smul]
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self x)

end

end CFSG
