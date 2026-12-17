module

public import CFSG.LocalAnalysis.EvenSporadicStandard.HNRecog.Section3.Classes
import CFSG.LocalAnalysis.EvenSporadicStandard.HNRecog.Section3.GzClass.CBridgeA

namespace CFSG.EvenSporadicStandard.HNRecog.Section3
open CFSG.EvenSporadicStandard.HNRecog
variable {G : Type} [Group G]

public theorem gzNo_sq_mem_zpowers {a z : G} (h : IsF5Type a z) {q : G} (hq : q ∈ Qz z) :
    q ^ 2 ∈ Subgroup.zpowers z := by
  have hQ := isExtraspecialPlusByA5WrTwoWith_pCore h.cent_z
  obtain ⟨y, hy, rfl⟩ := Subgroup.mem_map.mp hq
  have h1 := fiberLe_sq_mem_centerOf hQ.plus hy
  rw [centerOf_eq_zpowers h.orderOf_z hQ] at h1
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp h1
  refine Subgroup.mem_zpowers_iff.mpr ⟨k, ?_⟩
  have h2 := congrArg Subtype.val hk
  simpa [Subgroup.coe_zpow, Subgroup.coe_pow, GxSelf] using h2

end CFSG.EvenSporadicStandard.HNRecog.Section3
