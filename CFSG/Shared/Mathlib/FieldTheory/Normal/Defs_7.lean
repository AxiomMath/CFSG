module

public import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.FieldTheory.Normal.Defs
import Mathlib.GroupTheory.IsPerfect
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.Order.CompletePartialOrder
import Mathlib.RingTheory.IntegralDomain
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Topology.Defs.Basic
import TauCeti.Algebra.Group.Subgroup.Map

namespace CFSG
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G] {L : Subgroup G}

omit [Finite G] in
public theorem commutator_le_left_of_le_normalizer {A L : Subgroup G}
    (h : L ≤ Subgroup.normalizer (A : Set G)) : ⁅A, L⁆ ≤ A :=
  Subgroup.le_normalizer_iff_commutator_le_left.mp h

end CFSG
