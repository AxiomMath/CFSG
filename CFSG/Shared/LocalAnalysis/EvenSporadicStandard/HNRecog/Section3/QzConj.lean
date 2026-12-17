module

public import CFSG.LocalAnalysis.EvenSporadicStandard.HNRecog.Section3.Classes
import CFSG.LocalAnalysis.EvenSporadicStandard.HNRecog.Section3.QzConj

namespace CFSG.EvenSporadicStandard.HNRecog.Section3
open CFSG.EvenSporadicStandard.HNRecog
variable {G : Type} [Group G]

public theorem gzNo_conj_mem_Qz {z g q : G} (hg : g ∈ Gx z) (hq : q ∈ Qz z) : g * q * g⁻¹ ∈ Qz z := by
  have h1 := Qz_conj_mem g hq
  rwa [← mem_Gx.mp hg, mul_inv_cancel_right] at h1

end CFSG.EvenSporadicStandard.HNRecog.Section3
