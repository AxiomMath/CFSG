module

public import Init.Classical
public import Init.Core
public import Init.Data.Zero
public import Init.SimpLemmas
public import Mathlib.GroupTheory.Solvable
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Supplementary lemmas for `Mathlib.FieldTheory.Normal.Basic`

Lemmas about notions from `Mathlib.FieldTheory.Normal.Basic` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

lemma psuKg3_gl_solvable_one {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (h : Module.finrank F V = 1) :
    Group.IsSolvable (V ≃ₗ[F] V) := by
  apply Group.isSolvable_of_comm
  intro f g
  apply LinearEquiv.ext
  intro x
  by_cases hx : x = 0
  · simp [hx]
  · have hspan : Submodule.span F {x} = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [finrank_span_singleton hx, h]
    have hgx : g x ∈ Submodule.span F {x} := by rw [hspan]; trivial
    have hfx : f x ∈ Submodule.span F {x} := by rw [hspan]; trivial
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hgx
    obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.mp hfx
    have hc' : g x = c • x := hc.symm
    have hd' : f x = d • x := hd.symm
    show f (g x) = g (f x)
    calc f (g x) = f (c • x) := by rw [hc']
      _ = c • f x := by rw [map_smul]
      _ = c • (d • x) := by rw [hd']
      _ = (c * d) • x := by rw [smul_smul]
      _ = (d * c) • x := by rw [mul_comm]
      _ = d • (c • x) := by rw [smul_smul]
      _ = d • g x := by rw [hc']
      _ = g (d • x) := by rw [map_smul]
      _ = g (f x) := by rw [hd']

end CFSG
