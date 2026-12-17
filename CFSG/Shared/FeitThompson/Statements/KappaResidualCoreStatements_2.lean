module

public import CFSG.FeitThompson.Statements.KappaResidualCoreStatements
import CFSG.FeitThompson.Local.PrimeFreeFactorizationFixedSubgroupTransport

namespace CFSG.FeitThompson.Proofs
open CFSG.FeitThompson
open Subgroup
open CFSG.FeitThompson
set_option autoImplicit true
set_option maxSynthPendingDepth 3
universe u
variable {G : Type u} [Group G]

public theorem exists_isHallPiSubgroupOf_ge [Finite G] {π : Set ℕ} {M Q : Subgroup G}
    (hsolv : Group.IsSolvable ↥M) (hQM : Q ≤ M) (hQ : IsPiSubgroup π Q) :
    ∃ K : Subgroup G, IsHallPiSubgroupOf π K M ∧ Q ≤ K := by
  have hcard : Nat.card ↥(Q.subgroupOf M) = Nat.card ↥Q :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hQM).toEquiv
  have hpi : IsPiNumber π (Nat.card ↥(Q.subgroupOf M)) := by
    rw [hcard]; exact isPiSubgroup_iff_isPiNumber.1 hQ
  obtain ⟨H, hH, hQH⟩ := exists_isHallSubgroup_ge (π := π) (G := ↥M) hpi
  refine ⟨H.map M.subtype, ⟨Subgroup.map_subtype_le _, ?_⟩, ?_⟩
  · have hmap : (H.map M.subtype).subgroupOf M = H :=
      Subgroup.comap_map_eq_self_of_injective M.subtype_injective H
    rw [hmap]
    exact hH.isHallPiSubgroup
  · intro y hy
    have hmem : y ∈ (Q.subgroupOf M).map M.subtype := by
      rw [Subgroup.subgroupOf_map_subtype]
      exact ⟨hy, hQM hy⟩
    exact Subgroup.map_mono hQH hmem

end CFSG.FeitThompson.Proofs
