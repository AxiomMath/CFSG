module

public import Mathlib.Data.Set.Card
public import Mathlib.GroupTheory.Subgroup.Centralizer
import CFSG.Mathlib.Algebra.Group.Subgroup.Finite
import CFSG.Mathlib.GroupTheory.QuotientGroup.Finite

namespace CFSG.Quasithin.KGC31.Ru
variable {G : Type*} [Group G] [Finite G]

omit [Finite G] in
public theorem card_le_of_conj_mem (H : Subgroup G) (x : G) {T : Set G} (hT : T.Finite)
    (h : ∀ g ∈ H, g * x * g⁻¹ ∈ T) :
    Nat.card H ≤ T.ncard * Nat.card ↥(H ⊓ Subgroup.centralizer {x}) := by
  have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup
    ((H ⊓ Subgroup.centralizer {x}).subgroupOf H)
  rw [natCard_subgroupOf inf_le_left] at h1
  rw [h1]
  exact Nat.mul_le_mul_right _ (card_quot_le_of_conj_mem H x hT h)

end CFSG.Quasithin.KGC31.Ru
