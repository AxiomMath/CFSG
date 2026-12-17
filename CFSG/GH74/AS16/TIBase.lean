module

public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.NormNum.GCD

public section

namespace CFSG.GH74.AS16

open Subgroup
open scoped Pointwise

variable {G : Type*} [Group G]

theorem card_lt_of_le_of_not_mem [Finite G] {H K : Subgroup G} (hHK : H ≤ K) {x : G} (hxK : x ∈ K)
    (hxH : x ∉ H) : Nat.card H < Nat.card K := by
  by_contra hge
  push Not at hge
  exact hxH ((Subgroup.eq_of_le_of_card_ge hHK hge) ▸ hxK)

end CFSG.GH74.AS16
