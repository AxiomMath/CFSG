module

public import CFSG.Open.LocalVocabulary
import CFSG.GroupTheory.ElementaryAbelianTransport
import CFSG.HardMathSupport.Timmesfeld.SporadicRank.UpperBound
import CFSG.LocalAnalysis.PreuniquenessRankFour.Nongeneration
import CFSG.Walter.AStar.Subnormal

namespace CFSG.LocalAnalysis.RankThreeTheoremC.Hyp111
open CFSG.Open
variable {X : Type} [Group X] [Finite X] {p : ℕ}

public theorem pRank_le_of_sylow_inf [Fact p.Prime] (R : Sylow p X) {L : Subgroup X}
    (hL : L.IsSubnormal) {k : ℕ} (hk : CFSG.Open.pRank p ((R : Subgroup X) ⊓ L) ≤ k) :
    CFSG.Open.pRank p L ≤ k := by
  have hp : p.Prime := Fact.out
  obtain ⟨T, hT⟩ := CFSG.Walter.exists_sylow_map_eq_inf_of_isSubnormal R hL
  have hTop : CFSG.Open.pRank p (⊤ : Subgroup L) ≤ k := by
    refine CFSG.HardMathSupport.Timmesfeld.SporadicRank.pRank_le_of_sylow hp (T : Subgroup L)
      (Sylow.card_eq_multiplicity T) fun E hET hE => ?_
    obtain ⟨j, hj⟩ := IsPGroup.iff_card.mp (CFSG.Open.IsElemAbelian.isPGroup hE)
    have hle : E.map L.subtype ≤ (R : Subgroup X) ⊓ L := hT ▸ Subgroup.map_mono hET
    have hcard : Nat.card (E.map L.subtype) = p ^ j := by
      rw [Subgroup.card_map_of_injective L.subtype_injective, hj]
    have hjk := (CFSG.SectionRank.le_pRank hp.one_lt hle
      (CFSG.PreuniquenessRankFour.Helpers.elementary_abelian_map p hE _) hcard).trans hk
    rw [hj]
    exact Nat.pow_le_pow_right hp.pos hjk
  have e : (⊤ : Subgroup L).map L.subtype = L := by
    rw [← MonoidHom.range_eq_map, Subgroup.range_subtype]
  rw [← e, CFSG.PreuniquenessRankFour.Helpers.pRank_map_of_injective p hp L.subtype
    L.subtype_injective]
  exact hTop

end CFSG.LocalAnalysis.RankThreeTheoremC.Hyp111
