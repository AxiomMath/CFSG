module

public import CFSG.RankThree.PartTwo.Sec14.Item1446
public import CFSG.RankThree.PartTwo.Sec14.Std
public import CFSG.RankThree.PartTwo.Sec15.Notation
import CFSG.RankThree.PartTwo.Sec13.Item13Basic
import CFSG.RankThree.PartTwo.Sec14.Concrete
import CFSG.RankThree.PartTwo.Sec17.Item17Q0ProofTools

namespace CFSG.RankThree.PartTwo.Sec17.Proof17Q0
open CFSG
open CFSG.RankThree
open CFSG.RankThree.PartTwo
open CFSG.RankThree.PartTwo.Sec13
open CFSG.RankThree.PartTwo.Sec14
open CFSG.RankThree.PartTwo.Sec15
open CFSG.RankThree.PartTwo.Late
open CFSG.GH74.GLS
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G] {A : Subgroup G} {c : G} {L : Subgroup G}

public theorem pCoreOf_mem_scriptQ_of_cover (h : Sec14Std G A c L) (h1444 : Item1444 A (lB A))
    (h146 : Item146 A (lB A)) (hbot : ∃ B, IsHyperplane A B ∧ lB A B = ⊥)
    (h142 : Concl142 A (lB A)) {Y : Subgroup G} (hY : Y ∈ scriptY4 A (lB A))
    (hcov : Y = (Y ⊓ L) ⊔ CFSG.Open.pCoreOf 2 Y ∨ c ∈ Y) :
    CFSG.Open.pCoreOf 2 Y ∈ scriptQ A (lB A) := by
  have hA : IsE27 A := h.isE27
  have hcA : c ∈ A := h.toSec13Data.mem_A
  have hAY : A ≤ Subgroup.normalizer (Y : Set G) := hY.1.2
  have hAV : A ≤ Subgroup.normalizer (CFSG.Open.pCoreOf 2 Y : Set G) :=
    hAY.trans (CFSG.LieType.BorelTits.normalizer_le_normalizer_pCoreOf 2 Y)
  refine pCoreOf_mem_scriptQ_of_scriptY4 hA h146 hY
    (commutator_pCoreOf_mem_scriptQ hA h1444 h146 hbot hY) hcA ?_
    (inf_centralizer_mem_scriptQ_of_concl142 hA h142 h.toSec13Data.zpowers_mem_omegaA
      (isPiSubgroup_piCompl_pCoreOf Y) hAV)
  rcases hcov with hcov | hcY
  · exact Or.inr (commutatorElement_mem_of_eq_sup hcov
      (inf_le_left.trans (CFSG.LieType.BorelTits.le_normalizer_pCoreOf 2 Y)) (hAV hcA)
      (inf_le_right.trans h.toSec13Data.le_centralizer))
  · exact Or.inl hcY

end CFSG.RankThree.PartTwo.Sec17.Proof17Q0
