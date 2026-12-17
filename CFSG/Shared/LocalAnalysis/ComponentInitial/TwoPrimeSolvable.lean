module

public import Mathlib.GroupTheory.Solvable
public import Mathlib.SetTheory.Cardinal.Finite
import CFSG.LocalAnalysis.ComponentInitial.TwoPrimeSolvable
import CFSG.Mathlib.Data.Nat.PrimeFin

namespace CFSG.HardMathSupport.Solomon.Coordinator.LieComp
open CFSG.LocalAnalysis.ComponentInitial

public theorem isSolvable_of_card_two_three {G : Type*} [Group G] [Finite G] {a b : ℕ}
    (ha : a ≠ 0) (hb : b ≠ 0) (h : Nat.card G = 2 ^ a * 3 ^ b) : Group.IsSolvable G :=
  isSolvable_of_card_primeFactors_le_two (h ▸ card_primeFactors_two_three a b ha hb)

end CFSG.HardMathSupport.Solomon.Coordinator.LieComp
