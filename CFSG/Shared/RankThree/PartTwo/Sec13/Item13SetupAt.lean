module

public import CFSG.RankThree.PartTwo.Sec13.Notation
import CFSG.RankThree.PartTwo.Sec13.Item13Basic
import CFSG.RankThree.PartTwo.Sec13.Item13SetupAt

namespace CFSG.RankThree.PartTwo.Sec13.Item134Arg128Fail
open CFSG
open CFSG.RankThree
open CFSG.RankThree.LocalRank
open CFSG.RankThree.PartTwo
open CFSG.RankThree.PartTwo.Sec13
variable {G : Type} [Group G] [Finite G] {A : Subgroup G}

public theorem inf_thetaQuotCentralizer_eq {a : G} {J : Subgroup G} (hJ : Sec13Data G A a J) :
    A ⊓ Sec4.thetaQuotCentralizer J = Subgroup.zpowers a := by
  have h1 := hJ.sectionCentralizer_eq
  rw [sectionCentralizer_eq_inf hJ.le_normalizer] at h1
  exact SetLike.coe_injective h1

end CFSG.RankThree.PartTwo.Sec13.Item134Arg128Fail
