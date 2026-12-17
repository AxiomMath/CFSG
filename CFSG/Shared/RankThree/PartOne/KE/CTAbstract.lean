module

public import CFSG.LieType.Chevalley.GraphFixedF4GroupRestriction
public import CFSG.RankThree.Lattice.SteinbergBIListMatrix
import CFSG.Mathlib.Algebra.Group.Defs
import CFSG.RankThree.PartOne.KE.CTAbstract

namespace CFSG.LieType.SeitzGeneration.ExcHighThree
open CFSG.LieType.Chevalley
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley
open CFSG.Blueprint.Chevalley.TwistTag
set_option linter.unusedSectionVars false

public theorem f4_local_two (L : Type) [Field L] :
    f4OrbitXUnit L 2 1 * f4OrbitYUnit L 2 (-1) * f4OrbitXUnit L 2 1 =
      ((TwistTag.E6.orbitWord (f4FoldedIndex 2)).map fun k => weylElt TwistTag.E6.tag L k 1).prod := by
  have hab : Commute (xUnit TwistTag.E6.tag L 2 1) (xUnit TwistTag.E6.tag L 4 1) :=
    commute_xUnit_xUnit (a := f4FoldedIndex 2) L (by decide) (by decide) 1 1
  have had : Commute (xUnit TwistTag.E6.tag L 2 1) (yUnit TwistTag.E6.tag L 4 (-1)) :=
    commute_xUnit_yUnit (a := f4FoldedIndex 2) L (by decide) (by decide) (by decide) 1 (-1)
  have hbc : Commute (xUnit TwistTag.E6.tag L 4 1) (yUnit TwistTag.E6.tag L 2 (-1)) :=
    commute_xUnit_yUnit (a := f4FoldedIndex 2) L (by decide) (by decide) (by decide) 1 (-1)
  simp only [f4OrbitXUnit, f4OrbitYUnit, f4_orbitWord_two, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one, HardMathSupport.Solomon.Coordinator.ChevQ.E6ThreeF4Close.weylElt_one_xyx]
  exact double_orbit_identity _ _ _ _ hab.eq had.eq hbc.eq

end CFSG.LieType.SeitzGeneration.ExcHighThree

namespace CFSG.LieType.SeitzGeneration.ExcHighThree
open CFSG.LieType.Chevalley
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley
open CFSG.Blueprint.Chevalley.TwistTag
set_option linter.unusedSectionVars false

public theorem f4_local_three (L : Type) [Field L] :
    f4OrbitXUnit L 3 1 * f4OrbitYUnit L 3 (-1) * f4OrbitXUnit L 3 1 =
      ((TwistTag.E6.orbitWord (f4FoldedIndex 3)).map fun k => weylElt TwistTag.E6.tag L k 1).prod := by
  have hab : Commute (xUnit TwistTag.E6.tag L 0 1) (xUnit TwistTag.E6.tag L 5 1) :=
    commute_xUnit_xUnit (a := f4FoldedIndex 3) L (by decide) (by decide) 1 1
  have had : Commute (xUnit TwistTag.E6.tag L 0 1) (yUnit TwistTag.E6.tag L 5 (-1)) :=
    commute_xUnit_yUnit (a := f4FoldedIndex 3) L (by decide) (by decide) (by decide) 1 (-1)
  have hbc : Commute (xUnit TwistTag.E6.tag L 5 1) (yUnit TwistTag.E6.tag L 0 (-1)) :=
    commute_xUnit_yUnit (a := f4FoldedIndex 3) L (by decide) (by decide) (by decide) 1 (-1)
  simp only [f4OrbitXUnit, f4OrbitYUnit, f4_orbitWord_three, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one, HardMathSupport.Solomon.Coordinator.ChevQ.E6ThreeF4Close.weylElt_one_xyx]
  exact double_orbit_identity _ _ _ _ hab.eq had.eq hbc.eq

end CFSG.LieType.SeitzGeneration.ExcHighThree
