module

public import CFSG.Assembly.LowTwoRankDefs
public import CFSG.LocalAnalysis.EvenSporadicStandard.RuStd.S2.InvConj

public section

namespace CFSG.EvenSporadicStandard.RuStd.S2.Glue

open Subgroup
open scoped Pointwise

theorem factorization_five : (877800 : ℕ).factorization 5 = 2 := by
  have h : (877800 : ℕ) = 5 ^ 2 * 35112 := by norm_num
  have h5 : Nat.Prime 5 := by norm_num
  have hn : ¬ 5 ∣ 35112 := by norm_num
  rw [h, Nat.factorization_mul (by norm_num) (by norm_num), add_apply,
    Nat.factorization_eq_zero_of_not_dvd hn, h5.factorization_pow]
  simp

end CFSG.EvenSporadicStandard.RuStd.S2.Glue
