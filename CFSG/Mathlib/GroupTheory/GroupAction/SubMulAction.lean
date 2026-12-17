module

public import Mathlib.Algebra.Group.Subgroup.Actions
public import Mathlib.GroupTheory.GroupAction.Defs
public import Init.Core
public import Mathlib.Basic.Finite.Defs

/-!
# Supplementary lemmas for `Mathlib.GroupTheory.GroupAction.SubMulAction`

Lemmas about notions from `Mathlib.GroupTheory.GroupAction.SubMulAction` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem orbit_subset_of_le {G α : Type*} [Group G] [MulAction G α] {K L : Subgroup G}
    (hKL : K ≤ L) (x : α) : MulAction.orbit ↥K x ⊆ MulAction.orbit ↥L x := by
  rintro _ ⟨⟨k, hk⟩, rfl⟩
  exact ⟨⟨k, hKL hk⟩, rfl⟩

section

theorem orbit_closure_eq {G X : Type*} [Group G] [MulAction G X] {S : Set G}
    (hS : Subgroup.closure S = ⊤) (x : X) :
    MulAction.orbit (Subgroup.closure S) x = MulAction.orbit G x := by
  ext y
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨g, rfl⟩
  · rintro ⟨g, rfl⟩
    exact ⟨⟨g, hS ▸ Subgroup.mem_top g⟩, rfl⟩

theorem restrictedSubgroupStabilizer {H : Type*} [Group H] {V : Type*} [MulAction H V]
    (K : Subgroup H) (x : V) :
    MulAction.stabilizer ↥K x = (MulAction.stabilizer H x).subgroupOf K := by
  ext k
  rw [MulAction.mem_stabilizer_iff, Subgroup.mem_subgroupOf, MulAction.mem_stabilizer_iff]
  rfl

section

open scoped Pointwise
open MulAction
variable {G : Type*} {Ω : Type*} [Group G] [MulAction G Ω] [Finite Ω]

omit [Finite Ω] in
/-- The suborbit of `α` at `α` itself is `{α}`. -/
lemma orbit_stabilizer_self (α : Ω) :
    orbit (stabilizer G α) α = {α} := by
  ext γ
  constructor
  · rintro ⟨⟨h, hh⟩, rfl⟩
    exact mem_stabilizer_iff.mp hh
  · rintro rfl
    exact mem_orbit_self _

end

end

end CFSG
