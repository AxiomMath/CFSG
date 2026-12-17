module

public import Mathlib.GroupTheory.IsPerfect
import CFSG.Mathlib.GroupTheory.IsPerfect
import CFSG.Shared.Mathlib.GroupTheory.IsPerfect

public section

namespace CFSG.EvenSporadicStandard.HSStd.InvCent

open Subgroup
open scoped commutatorElement

theorem isPerfect_of_simple_of_nonab {K : Type*} [Group K] {S : Subgroup K}
    (hS : IsSimpleGroup ↥S) (hnab : ∃ a ∈ S, ∃ b ∈ S, a * b ≠ b * a) :
    Group.IsPerfect ↥S := by
  obtain ⟨a, ha, b, hb, hab⟩ := hnab
  exact Sporadic.Fi24I301Cover.isPerfect_of_isSimpleGroup ⟨⟨a, ha⟩, ⟨b, hb⟩, fun h => hab (congrArg Subtype.val h)⟩

end CFSG.EvenSporadicStandard.HSStd.InvCent
