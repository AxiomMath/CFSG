module

public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.ElementaryAbelian
import CFSG.Mathlib.Algebra.Group.Subgroup.Defs

namespace CFSG.RankThree.PartTwo.Sec21.FF79.H4
open CFSG
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem v_elem_sub {X Y : Subgroup G} (hY : IsElementaryAbelian 3 ↥Y) (h : X ≤ Y) :
    IsElementaryAbelian 3 ↥X := by
  refine
    { toIsMulCommutative := ⟨⟨fun x y => Subtype.ext
        (v_comm hY.toIsMulCommutative (h x.2) (h y.2))⟩⟩
      exponent_dvd_p := ?_ }
  refine Monoid.exponent_dvd_iff_forall_pow_eq_one.2 fun g => Subtype.ext ?_
  exact elemPow_eq_one_of_isElementaryAbelian (p := 3) (A := Y) (g : G) (h g.2)

end CFSG.RankThree.PartTwo.Sec21.FF79.H4
