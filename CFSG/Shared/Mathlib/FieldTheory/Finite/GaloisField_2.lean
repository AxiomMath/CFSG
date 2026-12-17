module

public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.ElementaryAbelian
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.FieldTheory.Finite.GaloisField

namespace CFSG.LocalAnalysis.ComponentInitial.ChevTwoFactor
open Module
open scoped IsMulCommutative
variable {C : Type*} [Group C] [CFSG.IsElementaryAbelian 2 C]

public theorem finrank_additive [Finite C] {n : ℕ} (hC : Nat.card C = 2 ^ n) :
    finrank (ZMod 2) (Additive C) = n := by
  have hp := FiniteField.pow_finrank_eq_natCard 2 (Additive C)
  rw [show Nat.card (Additive C) = Nat.card C from rfl, hC] at hp
  exact Nat.pow_right_injective le_rfl hp

end CFSG.LocalAnalysis.ComponentInitial.ChevTwoFactor
