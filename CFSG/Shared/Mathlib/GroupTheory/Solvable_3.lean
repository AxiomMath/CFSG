module

public import Mathlib.GroupTheory.Solvable
import CFSG.Mathlib.GroupTheory.Commutator.Basic
import CFSG.Mathlib.GroupTheory.Solvable

namespace CFSG.SeitzReduction
open Subgroup
variable {G : Type*} [Group G]

public theorem perfect_le_of_le_sup {L K P : Subgroup G} (hKL : K ≤ normalizer (L : Set G))
    (hK : Group.IsSolvable K) (hP : ⁅P, P⁆ = P) (hPLK : P ≤ L ⊔ K) : P ≤ L := by
  set N := normalizer (L : Set G) with hN
  have hLN : L ≤ N := le_normalizer
  have hPN : P ≤ N := hPLK.trans (sup_le hLN hKL)
  set π := QuotientGroup.mk' (L.subgroupOf N) with hπ
  have hKs : Group.IsSolvable ((K.subgroupOf N).map π) := by
    have : Group.IsSolvable (K.subgroupOf N) :=
      Group.isSolvable_of_isSolvable_injective (f := (subgroupOfEquivOfLe hKL).toMonoidHom)
        (subgroupOfEquivOfLe hKL).injective
    exact Group.isSolvable_of_surjective (π.subgroupMap_surjective (K.subgroupOf N))
  have hPK : (P.subgroupOf N).map π ≤ (K.subgroupOf N).map π := by
    calc (P.subgroupOf N).map π ≤ ((L ⊔ K).subgroupOf N).map π :=
          map_mono fun x hx => mem_subgroupOf.2 (hPLK (mem_subgroupOf.1 hx))
      _ = (K.subgroupOf N).map π := by
          rw [subgroupOf_sup hLN hKL, Subgroup.map_sup,
            (Subgroup.map_eq_bot_iff _).2 (QuotientGroup.ker_mk' (L.subgroupOf N)).ge, bot_sup_eq]
  have hbot := perfect_eq_bot_of_le hKs
    (by rw [← map_commutator, commutator_subgroupOf_self hPN hP]) hPK
  rw [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk'] at hbot
  intro x hx
  exact mem_subgroupOf.1 (hbot (mem_subgroupOf.2 (show ((⟨x, hPN hx⟩ : N) : G) ∈ P from hx)))

end CFSG.SeitzReduction
