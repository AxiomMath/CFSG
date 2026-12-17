module

public import CFSG.LocalAnalysis.ComponentClassification.CatLeafInputs
import CFSG.Mathlib.Algebra.Group.Nat.Defs

public section

namespace CFSG.HardMathSupport.Lang.Proving

theorem pgl3_order_dvd_G2 (q : ℕ) :
    q ^ 3 * (q ^ 2 - 1) * (q ^ 3 - 1) ∣
      CFSG.ComponentClassification.CatLeaf.lieOrderNumerator .G2 0 q := by
  show q ^ 3 * (q ^ 2 - 1) * (q ^ 3 - 1) ∣ q ^ 6 * (q ^ 6 - 1) * (q ^ 2 - 1)
  refine ⟨q ^ 3 * (q ^ 3 + 1), ?_⟩
  rw [sixth_sub_one q]
  ring

theorem pgu3_order_dvd_G2 (q : ℕ) :
    q ^ 3 * (q ^ 2 - 1) * (q ^ 3 + 1) ∣
      CFSG.ComponentClassification.CatLeaf.lieOrderNumerator .G2 0 q := by
  show q ^ 3 * (q ^ 2 - 1) * (q ^ 3 + 1) ∣ q ^ 6 * (q ^ 6 - 1) * (q ^ 2 - 1)
  refine ⟨q ^ 3 * (q ^ 3 - 1), ?_⟩
  rw [sixth_sub_one q]
  ring

end CFSG.HardMathSupport.Lang.Proving
