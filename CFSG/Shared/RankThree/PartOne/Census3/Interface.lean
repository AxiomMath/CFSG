module

public import CFSG.Foundations.Basic
public import CFSG.RankThree.PartTwo.Census.Spin.Witness
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Classification
import CFSG.RankThree.PartOne.Census3.Interface
import CFSG.RankThree.PartTwo.Census.Spin.Exclude

namespace CFSG.RankThree.PartTwo.Census.Spin
open CFSG.Assembly
open CFSG.Assembly.RankThreeEven
open TauCeti

public theorem four_le_e_of_hasWitness {d : ValidLieTypeIndex} {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hk : 4 ≤ k) (h : HasWitness d.Group p k) [hfin : Finite (CFSGIndex.lie d).Group] :
    4 ≤ CFSG.twoLocalOddRank (CFSGIndex.lie d).Group := by
  have : Finite d.Group := hfin
  exact CFSG.RankThree.PartOne.Census3.four_le_twoLocalOddRank_of_localRank hp hp2
    (hk.trans (le_localRank_of_hasWitness hp h))

end CFSG.RankThree.PartTwo.Census.Spin
