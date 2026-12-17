module

public import Mathlib.GroupTheory.PGroup
public import Mathlib.Data.Rat.Floor

public section

namespace CFSG.GH74.GLS.Stage1.Thm6

open Subgroup

variable {G : Type*} [Group G]

@[expose] def IsSylow2In (P H : Subgroup G) : Prop :=
  P ≤ H ∧ IsPGroup 2 ↥P ∧ ¬ 2 ∣ P.relIndex H

end CFSG.GH74.GLS.Stage1.Thm6

end

namespace CFSG.GH74.GLS.Stage1.Thm6.Sec12

public theorem not_two_dvd_index_of_isSylow2In {X : Type*} [Group X] {P : Subgroup X}
    (hP : IsSylow2In P ⊤) : ¬ 2 ∣ P.index := by
  simpa [Subgroup.relIndex_top_right] using hP.2.2

end CFSG.GH74.GLS.Stage1.Thm6.Sec12
