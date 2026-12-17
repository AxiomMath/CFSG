module

public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.GroupTheory.NoncommCoprod

namespace CFSG
open Subgroup
variable {G : Type*} [Group G]

public theorem mem_sup_of_comm {H K : Subgroup G}
    (hHK : ∀ h ∈ H, ∀ k ∈ K, h * k = k * h) {y : G} (hy : y ∈ H ⊔ K) :
    ∃ h ∈ H, ∃ k ∈ K, h * k = y := by
  have hc : ∀ (h : ↥H) (k : ↥K), Commute (H.subtype h) (K.subtype k) := fun h k =>
    hHK h h.2 k k.2
  have hr : (H.subtype.noncommCoprod K.subtype hc).range = H ⊔ K := by
    rw [MonoidHom.noncommCoprod_range, range_subtype, range_subtype]
  rw [← hr] at hy
  obtain ⟨⟨h, k⟩, rfl⟩ := hy
  exact ⟨h, h.2, k, k.2, rfl⟩

end CFSG
