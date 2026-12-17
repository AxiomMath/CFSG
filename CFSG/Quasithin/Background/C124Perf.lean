module

public import CFSG.Quasithin.Background.B6Sections
public import CFSG.Quasithin.Background.E1Amb
import CFSG.Mathlib.GroupTheory.IsPerfect

set_option linter.unusedSectionVars false

public section

namespace CFSG.Quasithin.C124

open CFSG.Open CFSG.QuasithinUnique CFSG.Quasithin
open scoped commutatorElement

section Perfect

variable {G : Type*} [Group G]

theorem comm_map_eq {H : Type*} [Group H] (f : G →* H) {Y : Subgroup G} (h : ⁅Y, Y⁆ = Y) :
    ⁅Y.map f, Y.map f⁆ = Y.map f := by
  rw [← Subgroup.map_commutator, h]

variable [Finite G]

end Perfect

end CFSG.Quasithin.C124
