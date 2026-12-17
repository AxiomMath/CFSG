module

public import CFSG.RankThree.PartOne.S12.Hyp
import CFSG.Mathlib.Algebra.Group.Subgroup.ZPowers.Basic

namespace CFSG.RankThree.PartOne.KFU
open CFSG
open CFSG.RankThree
variable {G : Type} [Group G]

public theorem mem_cNormalizer_of_commute {c x : G} (hxc : x * c = c * x) : x ∈ cNormalizer c := by
  unfold cNormalizer
  rw [Subgroup.mem_normalizer_iff]
  intro g
  constructor
  · exact conj_mem_zpowers_of_commute hxc
  · intro hg
    have hx' : x⁻¹ * c = c * x⁻¹ := (Commute.inv_left (show Commute x c from hxc)).eq
    have := conj_mem_zpowers_of_commute hx' hg
    simpa [mul_assoc] using this

end CFSG.RankThree.PartOne.KFU
