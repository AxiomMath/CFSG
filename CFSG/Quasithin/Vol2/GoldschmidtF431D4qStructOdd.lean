module

public import CFSG.LocalAnalysis.QuasithinUnique.Constrained.Setup.LayerBin

public section

namespace CFSG.Quasithin.H13.F431.D4q.Struct

open CFSG.QuasithinUnique CFSG.Open
open CFSG.QuasithinUnique.Setup.Layer (isSylowTwoOf_map_mulEquiv normal_subgroupOf_map_iff)

section Subgroups

variable {G G' : Type*} [Group G] [Group G']

theorem isSylowTwoOf_bot_of_odd {G : Type*} [Group G] [Finite G] (H : Subgroup G)
    (hodd : Odd (Nat.card H)) : IsSylowTwoOf (⊥ : Subgroup G) H := by
  refine ⟨bot_le, IsPGroup.of_card (n := 0) (by simp), ?_⟩
  have h := Subgroup.relIndex_mul_card (⊥ : Subgroup G) H
  rw [inf_eq_left.2 bot_le] at h
  simp only [Subgroup.card_bot, mul_one] at h
  change ¬ 2 ∣ (⊥ : Subgroup G).relIndex H
  rw [h]
  exact fun hd => Nat.not_even_iff_odd.2 hodd (even_iff_two_dvd.2 hd)

end Subgroups

end CFSG.Quasithin.H13.F431.D4q.Struct
