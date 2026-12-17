module

public import Mathlib.GroupTheory.IsPerfect
import CFSG.Mathlib.GroupTheory.Subgroup.Centralizer
import CFSG.Shared.Mathlib.Tactic.Group_2

public section

open scoped commutatorElement

namespace CFSG.RankThree.PartTwo.Sec4.Census.Karpilovsky.Proving

variable {G : Type*} [Group G]

theorem le_of_isPerfect_of_le_sup_center {T C K : Subgroup G}
    (hT : Group.IsPerfect T) (hC : C ≤ Subgroup.center G) (hK : Group.IsPerfect K)
    (hKTC : K ≤ T ⊔ C) : K ≤ T := by
  have : C.Normal := ⟨fun n hn g => by
    rw [Subgroup.mem_center_iff.mp (hC hn) g, mul_assoc, mul_inv_cancel, mul_one]
    exact hn⟩
  have hTC : ⁅T ⊔ C, T ⊔ C⁆ ≤ ⁅T, T⁆ := by
    rw [Subgroup.commutator_le]
    intro g hg h hh
    obtain ⟨t, ht, c, hc, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp hg
    obtain ⟨t', ht', c', hc', rfl⟩ := Subgroup.mem_sup_of_normal_right.mp hh
    have e : ⁅t * c, t' * c'⁆ = ⁅t, t'⁆ := by
      rw [StandardType.TwoLocalAt.commutatorElement_mul_center_left (hC hc),
        StandardType.TwoLocalAt.commutatorElement_mul_center_right (hC hc')]
    rw [e]
    exact Subgroup.commutator_mem_commutator ht ht'
  have hKK : ⁅K, K⁆ ≤ ⁅T ⊔ C, T ⊔ C⁆ := Subgroup.commutator_mono hKTC hKTC
  calc K = ⁅K, K⁆ := Subgroup.commutator_eq_self.symm
    _ ≤ ⁅T, T⁆ := hKK.trans hTC
    _ = T := Subgroup.commutator_eq_self

end CFSG.RankThree.PartTwo.Sec4.Census.Karpilovsky.Proving

end
