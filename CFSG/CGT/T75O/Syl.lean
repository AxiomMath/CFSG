module

public import Mathlib.Data.Rat.Floor
public import Mathlib.GroupTheory.PGroup

public section

namespace CFSG.CGT.T75O

theorem le_of_normalizes_of_card_le {G : Type*} [Group G] [Finite G] {T S : Subgroup G}
    (hT : IsPGroup 2 T) (hS : IsPGroup 2 S) (hST : S ≤ Subgroup.normalizer (T : Set G))
    (hmax : ∀ K : Subgroup G, IsPGroup 2 K → Nat.card K ≤ Nat.card S) : T ≤ S := by
  have hTS : IsPGroup 2 ↥(T ⊔ S) := hT.to_sup_of_normal_left' hS hST
  have h1 : Nat.card ↥(T ⊔ S) ≤ Nat.card S := hmax _ hTS
  have h2 : T ⊔ S = S := (Subgroup.eq_of_le_of_card_ge (le_sup_right : S ≤ T ⊔ S) h1).symm
  exact h2 ▸ le_sup_left

end CFSG.CGT.T75O
