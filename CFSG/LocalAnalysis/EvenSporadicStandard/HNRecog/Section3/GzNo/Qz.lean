module

public import CFSG.LocalAnalysis.EvenSporadicStandard.HNRecog.Section3.LocalGz
import CFSG.LocalAnalysis.EvenSporadicStandard.HNRecog.Section3.GzClass.CBridgeB
import CFSG.LocalAnalysis.EvenSporadicStandard.HNRecog.Section3.QzConj
import CFSG.Mathlib.GroupTheory.OrderOfElement
import CFSG.Shared.LocalAnalysis.EvenSporadicStandard.HNRecog.Section3.QzConj

public section

namespace CFSG.EvenSporadicStandard.HNRecog.Section3

open CFSG.EvenSporadicStandard.HNRecog

variable {G : Type} [Group G]

theorem gzNo_commute_of_mem_inf {a z x d t : G} (h : IsF5Type a z) (hd : d ∈ Qz z ⊓ Gx x)
    (ht : t ∈ Qz z ⊓ Qz x) (hzx : z ∉ Qz x) : d * t = t * d := by
  rw [Subgroup.mem_inf] at hd ht
  rcases (gzNo_mem_zpowers_iff h.orderOf_z).mp
      (commutatorElement_mem_zpowers_of_mem_Qz h hd.1 ht.1) with h2 | h2
  · exact commutatorElement_eq_one_iff_mul_comm.mp h2
  · refine absurd ?_ hzx
    rw [← h2, commutatorElement_def]
    exact mul_mem (gzNo_conj_mem_Qz hd.2 ht.2) (inv_mem ht.2)

theorem gzNo_cbarCent_mul {z : G} (x q : ↥(Gx z)) (hq : (q : G) ∈ Qz z) :
    CbarCent z (x * q) = CbarCent z x := by
  have hq1 : barOf z q = 1 := (barOf_eq_one_iff q).mpr hq
  have h1 : barOf z (x * q) = barOf z x := by
    have h2 : barOf z (x * q) = barOf z x * barOf z q := rfl
    rw [h2, hq1, mul_one]
  show Subgroup.centralizer ({barOf z (x * q)} : Set (Gbar z)) =
    Subgroup.centralizer ({barOf z x} : Set (Gbar z))
  rw [h1]

end CFSG.EvenSporadicStandard.HNRecog.Section3
