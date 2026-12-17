module

public import CFSG.Quasithin.Background.A4Defs
import CFSG.Mathlib.GroupTheory.PGroup

namespace CFSG.Quasithin
variable {G : Type*} [Group G]

public theorem oTwoUpper_sup_eq {H K : Subgroup G} (hH : H = oTwoUpper H) (hK : IsPGroup 2 ↥K)
    (hKN : K ≤ Subgroup.normalizer (H : Set G)) : oTwoUpper (H ⊔ K) = H := by
  refine (eq_oTwoUpper_of_pow_mem le_sup_left (fun x hx => ?_) hH).symm
  exact exists_pow_mem hK hKN hx

end CFSG.Quasithin
