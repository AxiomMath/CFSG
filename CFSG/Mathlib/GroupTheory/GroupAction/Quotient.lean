module

public import Mathlib.GroupTheory.GroupAction.Quotient
public import Init.Core
public import Init.Data.Int.Basic
public import Mathlib.GroupTheory.GroupAction.FixedPoints
public import Mathlib.GroupTheory.Perm.Support.Basic
public import Mathlib.GroupTheory.Perm.Support.Disjoint
public import Mathlib.GroupTheory.Perm.Support.Finset.Basic
public import Mathlib.GroupTheory.Perm.Support.Finset.Card
public import Mathlib.GroupTheory.Perm.Support.NoncommProd

/-!
# Supplementary lemmas for `Mathlib.GroupTheory.GroupAction.Quotient`

Lemmas about notions from `Mathlib.GroupTheory.GroupAction.Quotient` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

section

open scoped Pointwise
open MulAction
variable {G : Type*} [Group G]

theorem normalCore_smul_eq {K : Subgroup G} {x : G} (hx : x ∈ K.normalCore)
    (c : G ⧸ K) : x • c = c := by
  rw [Subgroup.normalCore_eq_ker, MonoidHom.mem_ker] at hx
  exact congrArg (fun π : Equiv.Perm (G ⧸ K) => π c) hx

end

section

variable {G : Type*} [Group G]

theorem smul_mk_eq_iff {M : Subgroup G} (v g : G) :
    v • (QuotientGroup.mk g : G ⧸ M) = QuotientGroup.mk g ↔ g⁻¹ * v * g ∈ M := by
  rw [MulAction.Quotient.smul_mk, eq_comm, QuotientGroup.eq, smul_eq_mul, ← mul_assoc]

end

section

variable {T : Type} [Group T]

set_option linter.unusedSectionVars false in
theorem existsUnique_fixed {M : Subgroup T} {a : T} (haM : a ∈ M)
    (h : ∀ x : T, x⁻¹ * a * x ∈ M → x ∈ M) : ∃! c : T ⧸ M, a • c = c := by
  refine ⟨((1 : T) : T ⧸ M), ?_, ?_⟩
  · show ((a * 1 : T) : T ⧸ M) = ((1 : T) : T ⧸ M)
    rw [QuotientGroup.eq]
    simpa using M.inv_mem haM
  · intro c hc
    revert hc
    refine QuotientGroup.induction_on c fun x => ?_
    intro hc
    have hx : ((a * x : T) : T ⧸ M) = (x : T ⧸ M) := hc
    rw [QuotientGroup.eq] at hx
    have hx' : x⁻¹ * a * x ∈ M := by simpa [mul_assoc] using M.inv_mem hx
    have hxM := h x hx'
    show (x : T ⧸ M) = ((1 : T) : T ⧸ M)
    rw [QuotientGroup.eq]
    simpa using M.inv_mem hxM

end

section

open Subgroup in
theorem mem_fixedPoints_zpowers {Ω : Type*} {σ : Equiv.Perm Ω} {x : Ω} :
    x ∈ MulAction.fixedPoints (zpowers σ) Ω ↔ σ x = x := by
  rw [MulAction.mem_fixedPoints]
  constructor
  · intro h
    exact h ⟨σ, mem_zpowers σ⟩
  · rintro h ⟨g, hg⟩
    obtain ⟨k, rfl⟩ := mem_zpowers_iff.mp hg
    show (σ ^ k) x = x
    exact (Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self h k)

section

variable {G : Type*} [Group G] {M : Subgroup G}

end

end

end CFSG
