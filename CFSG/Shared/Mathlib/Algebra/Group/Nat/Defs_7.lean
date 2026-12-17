module

public import Certificates.Data.Kernel.Spor.Chain
public import Mathlib.Algebra.Group.Nat.Defs
import CFSG.Mathlib.Algebra.Group.Nat.Defs

namespace CFSG.KS.SporSch

public theorem hasBit_iff (M l : Nat) : hasBit M l = true ↔ M.testBit l = true := by
  unfold hasBit
  rw [Nat.blt_eq]
  change 0 < M &&& 1 <<< l ↔ _
  rw [Nat.one_shiftLeft, land_two_pow]
  split_ifs with h
  · exact iff_of_true (Nat.two_pow_pos l) h
  · exact iff_of_false (lt_irrefl 0) h

end CFSG.KS.SporSch

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo.K330Cfg

public theorem k330c_three_dvd_four_add_sq_add_one {q : ℕ} (h : ¬ 3 ∣ q) :
    3 ∣ q ^ 4 + q ^ 2 + 1 := by
  obtain ⟨k, hk⟩ := rest_three_dvd_sq_sub_one h
  have h0 : 0 < q := Nat.pos_of_ne_zero (by rintro rfl; exact h (dvd_zero 3))
  have hq2 : q ^ 2 = 3 * k + 1 := by
    have : 1 ≤ q ^ 2 := Nat.one_le_pow _ _ h0
    omega
  refine ⟨3 * k ^ 2 + 3 * k + 1, ?_⟩
  rw [show q ^ 4 = (q ^ 2) ^ 2 by ring, hq2]
  ring

end CFSG.LocalAnalysis.UniquenessCase.PartTwo.K330Cfg
