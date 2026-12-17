module

public import CFSG.Foundations.Basic
public import CFSG.Open.PGLModelDefs
import CFSG.RankThree.PartTwo.Sec13.Item13Models

namespace CFSG.RankThree.PartTwo.Sec4.Census
open CFSG
open CFSG.Assembly.LowTwoRank
open CFSG.Assembly.RankThreeEven (projSL projSU)

public theorem false_of_isQuasisimple_projSU_three_two {X : Type} [Group X] (hq : IsQuasisimple X)
    (f : X ⧸ Subgroup.center X ≃* projSU 3 2 1) : False := by
  have : IsSimpleGroup (X ⧸ Subgroup.center X) := hq.2.1
  have := Sec13.isSolvable_projSU_two
  have hsolv : Group.IsSolvable (X ⧸ Subgroup.center X) :=
    Group.isSolvable_of_surjective (f := f.symm.toMonoidHom) f.symm.surjective
  obtain ⟨x, y, hxy⟩ := hq.2.2
  exact hxy (IsSimpleGroup.comm_iff_isSolvable.mpr hsolv x y)

end CFSG.RankThree.PartTwo.Sec4.Census
