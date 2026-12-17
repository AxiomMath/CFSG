module

public import CFSG.LocalAnalysis.EvenSporadicStandard.HNRecog.Section3.Classes
import CFSG.LocalAnalysis.EvenSporadicStandard.HNRecog.Section3.Fusion3.Conj
import CFSG.LocalAnalysis.EvenSporadicStandard.HNRecog.Section3.Orbits
import CFSG.Mathlib.Algebra.Group.Conj

namespace CFSG.EvenSporadicStandard.HNRecog.Section3
open CFSG.EvenSporadicStandard.HNRecog
variable {G : Type} [Group G]

public lemma tab5_conj_mem_orb2B {a z k c : G} (hk : k ∈ Gx a) (hc : c ∈ orb2B a z a) :
    k * c * k⁻¹ ∈ orb2B a z a := by
  refine ⟨sixA_isConj_conj hc.1, ?_⟩
  rw [mul_conj_of_fix (sixA_conj_fix hk)]
  exact sixA_isConj_conj hc.2

end CFSG.EvenSporadicStandard.HNRecog.Section3
