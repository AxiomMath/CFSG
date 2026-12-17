module

public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
import CFSG.Quasithin.Background.F1Basic

namespace CFSG.Quasithin.Stroth.Rq.Track
open Subgroup
open CFSG.Quasithin
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem inf_sup_le_sup_inf {L Q M : Subgroup G} (hLM : L ≤ M)
    (hLQ : L ≤ Subgroup.normalizer (Q : Set G)) :
    (L ⊔ Q) ⊓ M ≤ L ⊔ Q ⊓ M := by
  intro x hx
  obtain ⟨hxLQ, hxM⟩ := Subgroup.mem_inf.mp hx
  have hxQL : x ∈ Q ⊔ L := by rwa [sup_comm]
  obtain ⟨q, hq, l, hl, rfl⟩ := (F1.mem_sup_iff_exists_mul_of_normalizes hLQ).mp hxQL
  have hqM : q ∈ M := by
    have : (q * l) * l⁻¹ ∈ M := M.mul_mem hxM (M.inv_mem (hLM hl))
    simpa using this
  exact (L ⊔ Q ⊓ M).mul_mem
    (Subgroup.mem_sup_right (Subgroup.mem_inf.mpr ⟨hq, hqM⟩)) (Subgroup.mem_sup_left hl)

end CFSG.Quasithin.Stroth.Rq.Track
