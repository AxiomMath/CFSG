module

public import Init.Core
public import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic
public import Mathlib.Data.Fintype.Defs
public import Mathlib.GroupTheory.GroupAction.Defs

/-!
# Supplementary lemmas for `Mathlib.GroupTheory.Coset.Basic`

Lemmas about notions from `Mathlib.GroupTheory.Coset.Basic` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

section

open scoped Pointwise
open MulAction
variable {G : Type} [Group G] [Finite G] {Ω : Type} [Fintype Ω] [DecidableEq Ω] [MulAction G Ω]

omit [Finite G] [Fintype Ω] [DecidableEq Ω] in
theorem smul_mem_of_mem_stabilizer {g : G} {s : Set Ω} (hg : g ∈ stabilizer G s)
    {ω : Ω} (hω : ω ∈ s) : g • ω ∈ s := by
  rw [← mem_stabilizer_iff.mp hg]
  exact Set.smul_mem_smul_set hω

end

end CFSG
