module

public import Mathlib.GroupTheory.SpecificGroups.Quaternion
import CFSG.Mathlib.GroupTheory.SpecificGroups.Quaternion

namespace CFSG.ComponentClassification.CatLeafProof

public theorem injective_of_quaternion_a_two {G : Type*} [Group G] (q : QuaternionGroup 2 →* G)
    (hq : q (QuaternionGroup.a 2) ≠ 1) : Function.Injective q := by
  rw [injective_iff_map_eq_one]
  intro g hg
  rcases quaternion_eq_one_or g with h | h | h
  · exact h
  · exact absurd (h ▸ hg) hq
  · exact absurd (by rw [← h, map_pow, hg, one_pow]) hq

end CFSG.ComponentClassification.CatLeafProof

namespace CFSG.BrauerSuzuki.Helpers

public theorem unique_order_two_of_mulEquiv_quaternion
    {P : Type*} [Group P] {N : ℕ} [NeZero N]
    (e : P ≃* QuaternionGroup N) {x y : P}
    (hx : orderOf x = 2) (hy : orderOf y = 2) : x = y := by
  apply e.injective
  rw [quaternionGroup_eq_a_of_orderOf_eq_two (e.orderOf_eq x |>.trans hx),
    quaternionGroup_eq_a_of_orderOf_eq_two (e.orderOf_eq y |>.trans hy)]

end CFSG.BrauerSuzuki.Helpers
