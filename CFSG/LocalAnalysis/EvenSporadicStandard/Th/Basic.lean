module

public import Mathlib.GroupTheory.SpecificGroups.Cyclic

import Mathlib.Tactic.Group
import CFSG.Mathlib.Algebra.Group.Commutator
import CFSG.Mathlib.GroupTheory.GroupAction.Basic
import CFSG.Mathlib.GroupTheory.OrderOfElement

public section

namespace CFSG.EvenSporadicStandard.ThStd

open Subgroup
open scoped commutatorElement

variable {G : Type*} [Group G]

theorem commutator_sup_le_left {L R : Subgroup G} (hLR : R ≤ centralizer (L : Set G))
    (hR : ∀ r ∈ R, ∀ r' ∈ R, r * r' = r' * r) : ⁅L ⊔ R, L ⊔ R⁆ ≤ L := by
  have hcomm : ∀ l ∈ L, ∀ r ∈ R, l * r = r * l := fun l hl r hr =>
    mem_centralizer_iff.1 (hLR hr) l hl
  rw [Subgroup.commutator_le]
  intro x hx y hy
  obtain ⟨l, hl, r, hr, rfl⟩ := CFSG.exists_mul_of_mem_sup_of_le_centralizer hLR hx
  obtain ⟨l', hl', r', hr', rfl⟩ := CFSG.exists_mul_of_mem_sup_of_le_centralizer hLR hy
  rw [commutatorElement_mul_eq (Commute.symm (hcomm l' hl' r hr))
    (Commute.symm (hcomm l hl r' hr')) (hR r hr r' hr')]
  simp only [commutatorElement_def]
  exact L.mul_mem (L.mul_mem (L.mul_mem hl hl') (L.inv_mem hl)) (L.inv_mem hl')

end CFSG.EvenSporadicStandard.ThStd
