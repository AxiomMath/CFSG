module

public import CFSG.Open.StatedDefs
import CFSG.Mathlib.Algebra.Group.Subgroup.Map

public section

namespace CFSG.GGQ2Prime

open Subgroup CFSG.Open
open scoped commutatorElement

theorem x101Cover_commutator_eq_top_iff {H : Type} [Group H] (K : Subgroup H) :
    commutator K = ⊤ ↔ ⁅K, K⁆ = K := by
  have hm : (commutator K).map K.subtype = ⁅K, K⁆ := by
    show Subgroup.map K.subtype ⁅(⊤ : Subgroup K), (⊤ : Subgroup K)⁆ = ⁅K, K⁆
    rw [Subgroup.map_commutator, map_top_subtype]
  constructor
  · intro h
    rw [← hm, h, map_top_subtype]
  · intro h
    apply Subgroup.map_injective (f := K.subtype) Subtype.val_injective
    rw [hm, h, map_top_subtype]

private theorem x101Cover_bot_ne_top {H : Type} [Group H] [Nontrivial H] :
    (⊥ : Subgroup H) ≠ ⊤ := by
  intro h
  obtain ⟨x, y, hxy⟩ := exists_pair_ne H
  have hx : x ∈ (⊥ : Subgroup H) := by rw [h]; exact Subgroup.mem_top x
  have hy : y ∈ (⊥ : Subgroup H) := by rw [h]; exact Subgroup.mem_top y
  exact hxy ((Subgroup.mem_bot.1 hx).trans (Subgroup.mem_bot.1 hy).symm)

end CFSG.GGQ2Prime
