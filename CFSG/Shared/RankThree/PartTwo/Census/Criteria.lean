module

public import CFSG.Assembly.RankThreeEvenDefs
import CFSG.GroupTheory.ElementaryAbelianTransport
import CFSG.RankThree.PartTwo.Census.Criteria
import Lean.Elab.Tactic.Omega.MinNatAbs

namespace CFSG.RankThree.PartTwo.Sec4.Census.RankOmegaF4
open CFSG
open CFSG.RankThree.PartTwo
open CFSG.Assembly.RankThreeEven (projSL projSU projSp projOmegaPlus projOmegaMinus f4TwoIndex localRank projImage orthogonalPlus orthogonalMinus plusQuadForm minusQuadForm)
open CFSG.RankThree.PartTwo.Census (le_localRank_of_le_normalizer localRank_eq_of_mulEquiv)
open scoped commutatorElement

public theorem le_localRank_of_le {Q : Type} [Group Q] {H : Subgroup Q} [Finite H] {p k : ℕ}
    (hp : p.Prime) {P E : Subgroup Q} (hPH : P ≤ H) (hEH : E ≤ H) (hP : P ≠ ⊥)
    (hP2 : IsPGroup 2 P) (hE : CFSG.Assembly.IsElemAbelian p E) (hc : Nat.card E = p ^ k)
    (hEP : E ≤ Subgroup.normalizer (P : Set Q)) : k ≤ localRank p H := by
  refine le_localRank_of_le_normalizer hp (P := P.subgroupOf H) (E := E.subgroupOf H) ?_
    (hP2.of_equiv (Subgroup.subgroupOfEquivOfLe hPH).symm) (LocalAnalysis.GorensteinLyons.SteinbergBK.isElemAbelian_subgroupOf_of_le hE) ?_ ?_
  · rw [Ne, Subgroup.subgroupOf_eq_bot]
    exact fun hd => hP (hd.eq_bot_of_le hPH)
  · rw [← hc]
    exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe hEH).toEquiv
  · intro x hx
    rw [Subgroup.mem_normalizer_iff]
    intro h
    rw [Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_mul,
      Subgroup.coe_inv]
    exact Subgroup.mem_normalizer_iff.1 (hEP (Subgroup.mem_subgroupOf.1 hx)) h

end CFSG.RankThree.PartTwo.Sec4.Census.RankOmegaF4
