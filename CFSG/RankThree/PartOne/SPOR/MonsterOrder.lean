module

public import CFSG.YGroups.Y443.TerminalOrder
import CFSG.Mathlib.Algebra.Group.Subgroup.ZPowers.Basic

public section

namespace CFSG.RankThree.PartOne.SPOR

open CFSG CFSG.YGroups CFSG.YGroups.Y443Edge
open CFSG.Open (MonsterY443Derived)

noncomputable def B433EquivB' :
    B433 ≃* Blueprint.NativeSporadic.B :=
  MulEquiv.ofBijective toNativeB CFSG.YGroups.Y443Edge.toNativeB_bijective

variable {G : Type*} [Group G] (f : MonsterY443Derived →* G)

end CFSG.RankThree.PartOne.SPOR
