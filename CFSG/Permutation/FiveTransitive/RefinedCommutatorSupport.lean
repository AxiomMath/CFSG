module

public import CFSG.Permutation.FiveTransitive.CommutatorSupportIntersection

public section

namespace CFSG

namespace FiveTransitive.RefinedCommutatorSupport

open Equiv
open scoped commutatorElement

def outsideEntry {X : Type*} [Fintype X] [DecidableEq X]
    (g h : Perm X) : Finset X :=
  Finset.univ.filter (fun x => x ∉ g.supportFinset ∧ h x ∈ g.supportFinset)

def fixedMovedImage {X : Type*} [Fintype X] [DecidableEq X]
    (g h : Perm X) : Finset X :=
  Finset.univ.filter (fun x => x ∈ g.supportFinset ∧ h x = x ∧ g x ∈ h.supportFinset)

@[simp] theorem mem_outsideEntry {X : Type*} [Fintype X] [DecidableEq X]
    (g h : Perm X) (x : X) :
    x ∈ outsideEntry g h ↔ x ∉ g.supportFinset ∧ h x ∈ g.supportFinset := by
  simp only [outsideEntry, Finset.mem_filter, Finset.mem_univ, true_and]

@[simp] theorem mem_fixedMovedImage {X : Type*} [Fintype X] [DecidableEq X]
    (g h : Perm X) (x : X) :
    x ∈ fixedMovedImage g h ↔ x ∈ g.supportFinset ∧ h x = x ∧ g x ∈ h.supportFinset := by
  simp only [fixedMovedImage, Finset.mem_filter, Finset.mem_univ, true_and]

private theorem disagreement_subset {X : Type*} [Fintype X] [DecidableEq X]
    (g h : Perm X) :
    CommutatorSupportIntersection.disagreement g h ⊆
      (g.supportFinset ∩ h.supportFinset) ∪ outsideEntry g h ∪ fixedMovedImage g h := by
  intro x hx
  have hne := (CommutatorSupportIntersection.mem_disagreement g h x).mp hx
  by_cases hg : x ∈ g.supportFinset
  · by_cases hh : x ∈ h.supportFinset
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
        (Or.inl (Finset.mem_inter.mpr ⟨hg, hh⟩))))
    · have hhfix : h x = x := by simpa only [Perm.mem_supportFinset_iff, not_not] using hh
      have hhs : g x ∈ h.supportFinset := by
        rw [Perm.mem_supportFinset_iff]
        intro hfix
        exact hne (by rw [hhfix, hfix])
      exact Finset.mem_union.mpr (Or.inr
        ((mem_fixedMovedImage g h x).mpr ⟨hg, hhfix, hhs⟩))
  · have hgfix : g x = x := by simpa only [Perm.mem_supportFinset_iff, not_not] using hg
    have hgs : h x ∈ g.supportFinset := by
      rw [Perm.mem_supportFinset_iff]
      intro hfix
      exact hne (by rw [hgfix, hfix])
    exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
      (Or.inr ((mem_outsideEntry g h x).mpr ⟨hg, hgs⟩))))

theorem card_support_commutator_le {X : Type*} [Fintype X] [DecidableEq X]
    (g h : Perm X) :
    ⁅g, h⁆.supportFinset.card ≤ (g.supportFinset ∩ h.supportFinset).card +
      (outsideEntry g h).card + (fixedMovedImage g h).card := by
  have hcard : ⁅g, h⁆.supportFinset.card =
      (CommutatorSupportIntersection.disagreement g h).card := by
    rw [CommutatorSupportIntersection.support_commutator_eq_image]
    exact Finset.card_image_of_injective _ (h * g).injective
  have hsub := Finset.card_le_card (disagreement_subset g h)
  have houter := Finset.card_union_le
    ((g.supportFinset ∩ h.supportFinset) ∪ outsideEntry g h) (fixedMovedImage g h)
  have hinner := Finset.card_union_le (g.supportFinset ∩ h.supportFinset) (outsideEntry g h)
  omega

theorem not_commute_of_fixed_moved_image {X : Type*}
    (g h : Perm X) (x : X) (hfix : h x = x) (hmove : h (g x) ≠ g x) :
    ¬ Commute g h := by
  intro hcomm
  have heq := congrArg (fun q : Perm X => q x) hcomm.eq
  simp only [Perm.mul_apply, hfix] at heq
  exact hmove heq.symm

end FiveTransitive.RefinedCommutatorSupport

end CFSG
