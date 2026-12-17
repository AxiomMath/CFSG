module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.Algebra.Ring.Action.End
public import Mathlib.GroupTheory.GroupAction.Defs

/-!
# Supplementary lemmas for `Mathlib.Algebra.Algebra.Tower`

Lemmas about notions from `Mathlib.Algebra.Algebra.Tower` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem fixed_of_mem_zpowers {K : Type} [Field K] {κ σ₀ : K ≃+* K}
    (h : σ₀ ∈ Subgroup.zpowers κ) {c : K} (hc : κ c = c) : σ₀ c = c := by
  have h1 : Subgroup.zpowers κ ≤ MulAction.stabilizer (K ≃+* K) c := by
    rw [Subgroup.zpowers_le, MulAction.mem_stabilizer_iff, RingAut.smul_def]
    exact hc
  have h2 := h1 h
  rwa [MulAction.mem_stabilizer_iff, RingAut.smul_def] at h2

end CFSG
