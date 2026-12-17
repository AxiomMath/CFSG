module

public import CFSG.Open.LocalVocabulary
import CFSG.GroupTheory.PGroup.ElemAbelianSq

namespace CFSG.ClassicalGroups.SLnThreeLocal
open CFSG.Open

public theorem one_le_pRank_of_orderOf {G : Type*} [Group G] [Finite G] {r : ℕ} [Fact r.Prime]
    {H : Subgroup G} {x : G} (hx : x ∈ H) (hxo : orderOf x = r) : 1 ≤ pRank r H := by
  have hcard : Nat.card (Subgroup.zpowers x) = r := by rw [Nat.card_zpowers, hxo]
  exact CFSG.SectionRank.le_pRank (Fact.out : r.Prime).one_lt (Subgroup.zpowers_le.mpr hx)
    (CFSG.GroupTheory.isElemAbelian_of_card_prime hcard) (by simpa using hcard)

end CFSG.ClassicalGroups.SLnThreeLocal
