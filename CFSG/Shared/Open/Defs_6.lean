module

public import CFSG.Open.Defs
import CFSG.HardMathSupport.Malle.E27Lie.Cross.PerfectQuotient

namespace CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8

public theorem r875le_noncentral_three {G : Type} [Group G] [Finite G] {K : Subgroup G}
    (hKq : CFSG.Open.IsQuasisimple K) (h3 : 3 ∣ Nat.card K) :
    ∃ y ∈ K, IsPGroup 3 (Subgroup.zpowers y) ∧ ∃ l ∈ K, y * l ≠ l * y := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hKperf : commutator ↥K = ⊤ := hKq.1
  let P : Sylow 3 ↥K := Classical.choice Sylow.nonempty
  have hnot := CFSG.HardMathSupport.Malle.E27Lie.not_sylow_le_center_of_perfect hKperf h3 P
  obtain ⟨y, hyP, hyZ⟩ := Set.not_subset.mp hnot
  have hyq : IsPGroup 3 (Subgroup.zpowers y) :=
    P.isPGroup.to_le (Subgroup.zpowers_le.mpr hyP)
  have hyZ' : ∃ l : ↥K, y * l ≠ l * y := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact hyZ (Subgroup.mem_center_iff.mpr fun g => (h g).symm)
  obtain ⟨l, hl⟩ := hyZ'
  refine ⟨(y : G), y.2, ?_, (l : G), l.2, ?_⟩
  · have hm := hyq.map K.subtype
    rwa [MonoidHom.map_zpowers K.subtype y] at hm
  · exact fun h => hl (Subtype.ext h)

end CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8
