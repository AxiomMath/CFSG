module

public import CFSG.LocalAnalysis.ComponentClassification.AutL2FactsSquareProd
public import Mathlib.GroupTheory.Subgroup.Simple

namespace CFSG.LocalAnalysis.RankThreeTheoremC.Hyp111
open CFSG.ComponentClassification.AutL2Facts
variable {L : Type*} [Group L]

public theorem simpleCentreless_of_simple [IsSimpleGroup L] (hLnab : ∃ a b : L, a * b ≠ b * a) :
    SimpleCentreless L := by
  obtain ⟨a, b, hab⟩ := hLnab
  refine ⟨fun N _ => IsSimpleGroup.eq_bot_or_eq_top_of_normal N, fun z hz => ?_, ⟨a, ?_⟩⟩
  · rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center L) with h | h
    · have hz' : z ∈ Subgroup.center L := Subgroup.mem_center_iff.mpr fun g => (hz g).symm
      rwa [h, Subgroup.mem_bot] at hz'
    · have ha : a ∈ Subgroup.center L := h ▸ Subgroup.mem_top a
      exact absurd (Subgroup.mem_center_iff.mp ha b).symm hab
  · rintro rfl
    exact hab (by rw [one_mul, mul_one])

end CFSG.LocalAnalysis.RankThreeTheoremC.Hyp111
