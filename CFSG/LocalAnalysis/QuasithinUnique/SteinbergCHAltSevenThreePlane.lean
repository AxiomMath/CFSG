module

public import Mathlib.GroupTheory.IndexNormal
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Combinatorics.SimpleGraph.Init
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.GroupTheory.Subgroup.Simple
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.NormNum.GCD

public section

namespace CFSG.QuasithinUnique

open MulAction Equiv Equiv.Perm
open scoped Pointwise

namespace SteinbergCH

theorem no_index_five_of_simple {G : Type*} [Group G] [IsSimpleGroup G]
    (hG : Nat.card G = 360) (H : Subgroup G) (hH : Nat.card H = 72) : False := by
  have hidx : H.index = 5 := by
    have := H.card_mul_index
    rw [hH, hG] at this
    omega
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal H.normalCore with h | h
  · have := H.index_normalCore_le_factorial_index
    rw [h, Subgroup.index_bot, hG, hidx] at this
    norm_num [Nat.factorial] at this
  · have hH' : H = ⊤ := top_le_iff.mp (h ▸ H.normalCore_le)
    rw [hH', Subgroup.index_top] at hidx
    omega

variable {S X : Type*} [Group S] [MulAction S X]

end SteinbergCH

open SteinbergCH

end CFSG.QuasithinUnique
