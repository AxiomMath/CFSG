module

public import Init.Classical
public import Init.Core
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.SimpLemmas
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.Module.Submodule.LinearMap
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Tactic.Abel

/-!
# Supplementary lemmas for `Mathlib.Algebra.Module.Submodule.LinearMap`

Lemmas about notions from `Mathlib.Algebra.Module.Submodule.LinearMap` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem ct_pr_pow_sub_mem_span {V : Type*} [AddCommGroup V] [Module ℤ V]
    (F : Module.End ℤ V) (S : Submodule ℤ V)
    (hmaps : ∀ s ∈ S, F s ∈ S) (hsub : ∀ v : V, F v - v ∈ S) (k : ℕ) (v : V) :
    (F ^ k) v - v ∈ S := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h : (F ^ (k + 1)) v - v = F ((F ^ k) v - v) + (F v - v) := by
      rw [pow_succ']
      simp only [mul_apply_eq_comp, map_sub]
      abel
    rw [h]
    exact S.add_mem (hmaps _ ih) (hsub v)

lemma sum_eq_sum_subgroup_of_supported
    {G M : Type*} [Group G] [Fintype G] [AddCommMonoid M]
    (H : Subgroup G) [Fintype H] (f : G → M)
    (hzero : ∀ g : G, g ∉ H → f g = 0) :
    (∑ g : G, f g) = ∑ h : H, f h := by
  classical
  let s : Finset G := Finset.univ.filter fun g : G => g ∈ H
  have hs : ∀ g : G, g ∈ s ↔ g ∈ H := by
    intro g
    simp [s]
  have hsub : ∑ g ∈ s, f g = ∑ h : H, f h :=
    Finset.sum_subtype (s := s) (p := fun g : G => g ∈ H) hs f
  calc
    (∑ g : G, f g) = ∑ g : G, if g ∈ H then f g else 0 := by
      refine Finset.sum_congr rfl ?_
      intro g _hg
      by_cases hgH : g ∈ H
      · simp [hgH]
      · simp [hgH, hzero g hgH]
    _ = ∑ g ∈ s, f g := by
      simpa [s] using
        (Finset.sum_filter (s := (Finset.univ : Finset G))
          (p := fun g : G => g ∈ H) f).symm
    _ = ∑ h : H, f h := hsub

section

open Finset
variable {M : Type*} [AddCommGroup M] [Finite M]

omit [Finite M] in
theorem coboundary_pow (g : Module.End ℤ M) (i : ℕ) (w : M) :
    (∑ j ∈ range i, g ^ j) (g w - w) = (g ^ i) w - w := by
  have := LinearMap.congr_fun (geom_sum_mul g i) w
  simpa [mul_apply_eq_comp] using this

end

end CFSG
