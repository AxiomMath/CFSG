module

public import CFSG.RankThree.PartTwo.Sec4.Notation
import CFSG.RankThree.PartTwo.Sec6.Item612Basic

namespace CFSG.RankThree.PartTwo.Sec13.Ronan138S
open CFSG
open CFSG.RankThree
open CFSG.RankThree.LocalRank
open CFSG.RankThree.PartTwo
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

public theorem mem_thetaQuotCentralizer_of_commute {L : Subgroup G} {x : G}
    (hx : ∀ l ∈ L, x * l = l * x) : x ∈ Sec4.thetaQuotCentralizer L := by
  have hxN : x ∈ Subgroup.normalizer (L : Set G) :=
    Subgroup.centralizer_le_normalizer _ (Subgroup.mem_centralizer_iff.mpr fun l hl =>
      (hx l hl).symm)
  refine Sec6.mem_thetaQuotCentralizer_iff.mpr ⟨hxN, fun l hl => ?_⟩
  rw [hx l hl, mul_inv_cancel_right, inv_mul_cancel]
  exact one_mem _

end CFSG.RankThree.PartTwo.Sec13.Ronan138S
