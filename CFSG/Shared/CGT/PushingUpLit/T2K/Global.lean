module

public import CFSG.CGT.PushingUpLit.T2K.Setup
import CFSG.CGT.PushingUpLit.T2K.Global
import CFSG.Mathlib.GroupTheory.Commutator.Basic

namespace CFSG.CGT.PushingUpLit.T2KSW.ClassThree
open CFSG
open CFSG.CGT.PushingUpLit
open CFSG.CGT.PushingUpLit.T2K
open scoped commutatorElement
open ClassThree
variable {G : Type} [Group G] [Finite G] {L : Subgroup G} {n : ℕ}

public theorem exists_noncomm_of_natBlock {L : Subgroup G} (h : NatBlock L n) :
    ∃ a b : G, a * b ≠ b * a := by
  by_contra hcomm
  push Not at hcomm
  exact ne_bot_of_natBlock h
    (eq_bot_of_perfect_of_comm h.perfect fun x _ y _ => hcomm x y)

end CFSG.CGT.PushingUpLit.T2KSW.ClassThree
