module

public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Set.Card

namespace CFSG.GH74.GLS.Stage2.Local.P27.L4
open Subgroup
variable {G : Type} [Group G]

public theorem card_le_four [Finite G] {K : Subgroup G} {p q r s : G}
    (h : ∀ g ∈ K, g = p ∨ g = q ∨ g = r ∨ g = s) : Nat.card ↥K ≤ 4 := by
  have hsub : (K : Set G) ⊆ ({p, q, r, s} : Set G) := by
    intro g hg
    rcases h g hg with rfl | rfl | rfl | rfl <;> simp
  have h1 : Nat.card ↥K = (K : Set G).ncard := by
    rw [← Nat.card_coe_set_eq]; rfl
  rw [h1]
  calc (K : Set G).ncard ≤ ({p, q, r, s} : Set G).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
    _ ≤ 4 := by
      refine (Set.ncard_insert_le p _).trans ?_
      refine Nat.succ_le_succ ((Set.ncard_insert_le q _).trans ?_)
      refine Nat.succ_le_succ ((Set.ncard_insert_le r _).trans ?_)
      rw [Set.ncard_singleton]

end CFSG.GH74.GLS.Stage2.Local.P27.L4

namespace Subgroup
set_option autoImplicit true
set_option maxSynthPendingDepth 3
universe u v
variable {G : Type u} {H : Type v} [Group G] [Group H]

public lemma natCard_lt_natCard_of_ne_top
    [Finite G] (H : Subgroup G) (hH : H ≠ ⊤) :
    Nat.card H < Nat.card G := by
  have h_ne : (H : Set G) ≠ Set.univ := by
    intro contra
    apply hH
    exact Subgroup.coe_eq_univ.mp contra
  exact Set.ncard_lt_card h_ne

end Subgroup

namespace CFSG.OddStandard.Harada75

public theorem dual_card_le_finset {G : Type} [Group G] [Finite G] (U : Subgroup G)
    (F : Finset G) (h : ∀ x ∈ U, x ∈ F) : Nat.card U ≤ F.card := by
  have h1 : (U : Set G) ⊆ (F : Set G) := fun x hx => h x hx
  have h2 := Set.ncard_le_ncard h1 (Finset.finite_toSet F)
  rw [Set.ncard_coe_finset] at h2
  rwa [← Nat.card_coe_set_eq] at h2

end CFSG.OddStandard.Harada75
