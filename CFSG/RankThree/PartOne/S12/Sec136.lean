module

public import CFSG.Adapters.ProjectiveSpecialLinear
public import CFSG.RankThree.PartOne.S12.Sec12Three

public section

namespace CFSG.RankThree.PartOne

open CFSG.Assembly CFSG.RankThree CFSG.RankThree.LocalRank CFSG.RankThree.GroupTheory
open CFSG.Assembly.LowTwoRank (StatedClassicalModel)

variable {G : Type} [Group G] [Finite G]

@[reducible, expose] def commGroupOf {E : Subgroup G} (hEc : ∀ a b : ↥E, a * b = b * a) : CommGroup ↥E :=
  { (inferInstance : Group ↥E) with mul_comm := hEc }

end CFSG.RankThree.PartOne
