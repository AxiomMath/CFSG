module

public import CFSG.LocalAnalysis.EvenSporadicStandard.HNRecog.Section3.SuborbitFacts
import CFSG.Mathlib.GroupTheory.OrderOfElement

namespace CFSG.EvenSporadicStandard.HNRecog.Section3Model
open CFSG.EvenSporadicStandard.HNRecog
open CFSG.EvenSporadicStandard.HNRecog.Section3

public theorem orderOf_eq_two_of_HIsA {G : Type} [Group G] {a z b x : G}
    (ha : a ∈ Subgroup.center G) (ha2 : orderOf a = 2) (hz2 : orderOf z = 2)
    (hb2 : orderOf b = 2) (hne : a * z ≠ 1) (h : HIsA a z b x) : orderOf x = 2 := by
  have haz2 : orderOf (a * z) = 2 := orderOf_mul_center_two ha ha2 hz2 hne
  unfold HIsA at h
  rcases h with h | h | h
  · exact (Section3.orderOf_eq_of_isConj_class h).symm.trans ha2
  · exact (Section3.orderOf_eq_of_isConj_class h).symm.trans haz2
  · exact (Section3.orderOf_eq_of_isConj_class h).symm.trans hb2

end CFSG.EvenSporadicStandard.HNRecog.Section3Model
