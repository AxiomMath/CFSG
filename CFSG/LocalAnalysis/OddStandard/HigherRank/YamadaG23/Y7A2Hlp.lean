module

public import CFSG.LocalAnalysis.OddStandard.HigherRank.G2Three.FrameDefs
import CFSG.Mathlib.GroupTheory.Subgroup.Centralizer

public section

namespace CFSG.OddStandard.HigherRank.YamadaG23

open Subgroup CFSG.Open CFSG.OddStandard.HigherRank.G2Three.Sec1

variable {G : Type} [Group G]

theorem y7a_conj_mem_centIn {V X : Subgroup G} {k m : G}
    (hV : ∀ a ∈ V, k * a * k⁻¹ ∈ V) (hkX : k ∈ normalizer (X : Set G))
    (hm : m ∈ centIn V X) : k * m * k⁻¹ ∈ centIn V X :=
  Subgroup.mem_inf.mpr
    ⟨hV m (Subgroup.mem_inf.mp hm).1,
      EvenSporadicStandard.ThStd.normalizer_conj_mem_centralizer hkX (Subgroup.mem_inf.mp hm).2⟩

end CFSG.OddStandard.HigherRank.YamadaG23
