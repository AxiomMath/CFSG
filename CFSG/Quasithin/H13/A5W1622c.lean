module

public import CFSG.Quasithin.H13.A5W1618l

public section

namespace CFSG.Quasithin.H13.A5

open CFSG.Open CFSG.QuasithinUnique CFSG.Quasithin

theorem isSylowTwoOf_map_top {A B : Type*} [Group A] [Finite A] [Group B] [Finite B]
    (φ : A →* B) (hφ : Function.Surjective φ) {S : Subgroup A} (hS : IsSylowTwoOf S ⊤) :
    IsSylowTwoOf (S.map φ) ⊤ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hidx : ¬ 2 ∣ S.index := by
    have := hS.2.2
    rwa [show (S.subgroupOf ⊤).index = S.index from Subgroup.relIndex_top_right S] at this
  refine ⟨le_top, hS.2.1.map φ, ?_⟩
  rw [show ((S.map φ).subgroupOf ⊤).index = (S.map φ).index from Subgroup.relIndex_top_right _]
  exact fun h => hidx (h.trans (Subgroup.index_map_dvd S hφ))

end CFSG.Quasithin.H13.A5
