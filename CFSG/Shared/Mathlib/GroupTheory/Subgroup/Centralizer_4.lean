module

public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
import CFSG.Mathlib.GroupTheory.GroupAction.Basic
import CFSG.Mathlib.GroupTheory.Subgroup.Centralizer

namespace CFSG.StandardType.ClassicalPosition.NbrLeaf

public lemma commutator_sup_central_le {U : Type} [Group U] {K Z : Subgroup U}
    (hZ : Z ≤ Subgroup.center U) : ⁅K ⊔ Z, K ⊔ Z⁆ ≤ ⁅K, K⁆ := by
  refine Subgroup.commutator_le.2 fun x hx y hy => ?_
  obtain ⟨k, hk, z, hz, rfl⟩ := (mem_sup_central hZ).1 hx
  obtain ⟨k', hk', z', hz', rfl⟩ := (mem_sup_central hZ).1 hy
  rw [nbrPSL_commutatorElement_mul_central_left (hZ hz),
    nbrPSL_commutatorElement_mul_central_right (hZ hz')]
  exact Subgroup.commutator_mem_commutator hk hk'

end CFSG.StandardType.ClassicalPosition.NbrLeaf
