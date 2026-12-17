module

public import Mathlib.GroupTheory.SpecificGroups.Alternating

public section

namespace CFSG.LocalAnalysis.RankThreeTheoremC.SmallRankE3

theorem orderOf_le_three_alternating_four (x : alternatingGroup (Fin 4)) : orderOf x ≤ 3 := by
  have h : ∀ y : alternatingGroup (Fin 4), y ^ 1 = 1 ∨ y ^ 2 = 1 ∨ y ^ 3 = 1 := by
    decide +kernel
  rcases h x with h1 | h2 | h3
  · exact (orderOf_le_of_pow_eq_one (by norm_num) h1).trans (by norm_num)
  · exact (orderOf_le_of_pow_eq_one (by norm_num) h2).trans (by norm_num)
  · exact orderOf_le_of_pow_eq_one (by norm_num) h3

end CFSG.LocalAnalysis.RankThreeTheoremC.SmallRankE3
