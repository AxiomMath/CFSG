module

public import CFSG.GH74.GLS.Stage2.Signalizer.Odd87CrossArith
public import CFSG.ClassicalGroups.UnitaryFlag.GroupData
public import CFSG.LinearAlgebra.LinearGroups.UnitaryOrder
import CFSG.Shared.ClassicalGroups.UnitaryFlag.GroupData

public section

namespace CFSG.GH74.GLS.Stage2.Signalizer.Odd87

open Matrix Subgroup CFSG CFSG.ClassicalGroups.UnitaryFlag CFSG.LocalAnalysis.ComponentInitial
  CFSG.Assembly.LowTwoRank

section Card

variable {p f : ℕ} {K : Type} [Field K]

theorem card_statedProj_su3 (h : UnitaryFieldData p f K) :
    Nat.card (StatedProj (StatedSU 3 (p ^ f) K)) = psu3Order (p ^ f) := by
  have := h.finite
  have hZ : Nat.card (unitaryScalars h 3) = Nat.gcd 3 (p ^ f + 1) := card_unitaryScalars h (by norm_num)
  have hSZ : Nat.card (unitarySU p f K 3) = Nat.card (unitaryPSU h 3) * Nat.gcd 3 (p ^ f + 1) := by
    rw [← hZ]
    exact Subgroup.card_eq_card_quotient_mul_card_subgroup _
  have hP : Nat.card (StatedProj (StatedSU 3 (p ^ f) K)) = Nat.card (unitaryPSU h 3) :=
    (Nat.card_congr (unitaryPSUEquiv h (by norm_num)).toEquiv).symm
  rw [hP, psu3Order, ← card_unitarySU_three h, hSZ]
  have hg : 0 < Nat.gcd 3 (p ^ f + 1) := Nat.gcd_pos_of_pos_left _ (by norm_num)
  exact (Nat.mul_div_cancel _ hg).symm

end Card

end CFSG.GH74.GLS.Stage2.Signalizer.Odd87
