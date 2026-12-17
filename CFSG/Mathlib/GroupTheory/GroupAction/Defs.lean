module

public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Algebra.Group.Pointwise.Set.Scalar
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Tactic.Group
public import Init.Core
public import Mathlib.GroupTheory.GroupAction.Basic

/-!
# Supplementary lemmas for `Mathlib.GroupTheory.GroupAction.Defs`

Lemmas about notions from `Mathlib.GroupTheory.GroupAction.Defs` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

open scoped Pointwise in
open Subgroup in
theorem conj_image_smul {G : Type*} [Group G] {V : Subgroup G} {x : G}
    (hx : x ∈ normalizer (V : Set G)) (y : G) :
    (fun g => x * g * x⁻¹) '' (y • (V : Set G)) = (x * y * x⁻¹) • (V : Set G) := by
  ext g
  constructor
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    refine ⟨x * v * x⁻¹, (mem_normalizer_iff.mp hx v).mp hv, ?_⟩
    simp only [smul_eq_mul]
    group
  · rintro ⟨v, hv, rfl⟩
    have hv' : x⁻¹ * v * x ∈ V := by
      have := (mem_normalizer_iff.mp (inv_mem hx) v).mp hv
      rwa [inv_inv] at this
    refine ⟨y * (x⁻¹ * v * x), ⟨x⁻¹ * v * x, hv', rfl⟩, ?_⟩
    simp only [smul_eq_mul]
    group

section

section

open scoped Pointwise
open MulAction
variable {G : Type*} {Ω : Type*} [Group G] [MulAction G Ω]

/-- Orbitals are `G`-invariant, pairwise. -/
lemma smul_pair_mem_orbit {p : Ω × Ω} (g : G) {a b : Ω}
    (h : (a, b) ∈ orbit G p) : (g • a, g • b) ∈ orbit G p := by
  have h2 := MulAction.smul_orbit g p ▸ Set.smul_mem_smul_set h
  rwa [Prod.smul_mk] at h2

end

end

end CFSG
