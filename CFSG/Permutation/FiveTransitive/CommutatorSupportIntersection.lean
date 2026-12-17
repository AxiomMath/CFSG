module

public import Mathlib.GroupTheory.Perm.Support.Basic
public import Mathlib.GroupTheory.Perm.Support.Disjoint
public import Mathlib.GroupTheory.Perm.Support.Finset.Basic
public import Mathlib.GroupTheory.Perm.Support.Finset.Card
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.Algebra.Group.Commutator

public section

namespace CFSG

namespace FiveTransitive.CommutatorSupportIntersection

open Equiv
open scoped commutatorElement

def disagreement {X : Type*} [Fintype X] [DecidableEq X] (g h : Perm X) : Finset X :=
  Finset.univ.filter (fun x => (g * h) x ≠ (h * g) x)

theorem mem_disagreement {X : Type*} [Fintype X] [DecidableEq X]
    (g h : Perm X) (x : X) : x ∈ disagreement g h ↔ g (h x) ≠ h (g x) := by
  change x ∈ Finset.univ.filter (fun y : X => (g * h) y ≠ (h * g) y) ↔ _
  rw [Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, Perm.mul_apply]

theorem disagreement_subset {X : Type*} [Fintype X] [DecidableEq X]
    (g h : Perm X) :
    disagreement g h ⊆
      (g.supportFinset ∩ h.supportFinset) ∪ (g.supportFinset ∩ h.supportFinset).image (g⁻¹ : Perm X) ∪
        (g.supportFinset ∩ h.supportFinset).image (h⁻¹ : Perm X) := by
  intro x hx
  have hne := (mem_disagreement g h x).mp hx
  by_cases hg : x ∈ g.supportFinset
  · by_cases hh : x ∈ h.supportFinset
    · exact Finset.mem_union.mpr (Or.inl
        (Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mpr ⟨hg, hh⟩))))
    · have hhfix : h x = x := by simpa only [Perm.mem_supportFinset_iff, not_not] using hh
      have hgs : g x ∈ g.supportFinset := Perm.apply_mem_supportFinset.mpr hg
      have hhs : g x ∈ h.supportFinset := by
        rw [Perm.mem_supportFinset_iff]
        intro hfix
        exact hne (by rw [hhfix, hfix])
      exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr
        (Finset.mem_image.mpr ⟨g x, Finset.mem_inter.mpr ⟨hgs, hhs⟩, g.symm_apply_apply x⟩))))
  · have hgfix : g x = x := by simpa only [Perm.mem_supportFinset_iff, not_not] using hg
    by_cases hh : x ∈ h.supportFinset
    · have hhs : h x ∈ h.supportFinset := Perm.apply_mem_supportFinset.mpr hh
      have hgs : h x ∈ g.supportFinset := by
        rw [Perm.mem_supportFinset_iff]
        intro hfix
        exact hne (by rw [hgfix, hfix])
      exact Finset.mem_union.mpr (Or.inr
        (Finset.mem_image.mpr ⟨h x, Finset.mem_inter.mpr ⟨hgs, hhs⟩, h.symm_apply_apply x⟩))
    · have hhfix : h x = x := by simpa only [Perm.mem_supportFinset_iff, not_not] using hh
      exact (hne (by simp only [hgfix, hhfix])).elim

private theorem commutator_apply_mul {X : Type*} (g h : Perm X) (x : X) :
    ⁅g, h⁆ ((h * g) x) = (g * h) x := by
  simp [commutatorElement_def, Perm.mul_apply]

theorem support_commutator_eq_image {X : Type*} [Fintype X] [DecidableEq X]
    (g h : Perm X) : ⁅g, h⁆.supportFinset = (disagreement g h).image (h * g) := by
  ext y
  constructor
  · intro hy
    refine Finset.mem_image.mpr ⟨(h * g)⁻¹ y, ?_, by simp⟩
    rw [mem_disagreement]
    have hne : ⁅g, h⁆ ((h * g) ((h * g)⁻¹ y)) ≠ (h * g) ((h * g)⁻¹ y) := by
      simpa using Perm.mem_supportFinset_iff.mp hy
    rw [commutator_apply_mul] at hne
    exact hne
  · intro hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    rw [Perm.mem_supportFinset_iff, commutator_apply_mul]
    exact (mem_disagreement g h x).mp hx

end FiveTransitive.CommutatorSupportIntersection

end CFSG
