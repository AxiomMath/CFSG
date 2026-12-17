module

public import CFSG.LocalAnalysis.EvenSporadicStandard.Induction.Hyp31
public import CFSG.Milestones.OO_odd_order_solvable
import CFSG.Mathlib.GroupTheory.IsPerfect
import CFSG.Shared.Milestones.OO_odd_order_solvable

public section

namespace CFSG.EvenSporadicStandard.Induction.Hyp

open Subgroup CFSG.EvenSporadicStandard.Solomon78

variable {H : Type} [Group H] [Finite H]

theorem klike_of_quot {IsK : GroupClass} {X : Subgroup H} (hq : CFSG.IsQuasisimple ↥X)
    (hX : IsK (↥X ⧸ CFSG.oddCore ↥X)) : KLike IsK X :=
  ⟨↥X ⧸ CFSG.oddCore ↥X, inferInstance, QuotientGroup.mk' (CFSG.oddCore ↥X),
    QuotientGroup.mk'_surjective _, by
      rw [QuotientGroup.ker_mk']
      exact oddCore_le_center hq, hX⟩

end CFSG.EvenSporadicStandard.Induction.Hyp
