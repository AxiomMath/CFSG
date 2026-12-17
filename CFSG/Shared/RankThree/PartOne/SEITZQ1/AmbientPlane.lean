module

public import CFSG.RankThree.PartOne.SEITZQ1.Defs
import CFSG.RankThree.PartOne.SEITZQ1.AmbientPlane

namespace CFSG.RankThree.PartOne.SEITZQ1
open CFSG.LieType.Ree
open scoped MatrixGroups

public theorem phi2Ambient_of_card {m : ℕ} (hm : 1 ≤ m) (K : Type) [Field K] [Finite K]
    [CharP K ReeTag.F4.prime] (hK : Nat.card K = 2 ^ (2 * m + 1)) : Phi2Ambient m K := by
  intro p hp hp5 hpq
  exact q1_phi2_plane hm hK hp hp5 hpq

end CFSG.RankThree.PartOne.SEITZQ1
