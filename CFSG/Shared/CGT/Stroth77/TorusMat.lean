module

public import CFSG.CGT.Stroth77.TorusMat
import Mathlib.RingTheory.Coprime.Lemmas

namespace CFSG.CGT.Stroth77

public theorem MatEq.of_three_pow_mul_witness {k : Fin 3 → ℕ} {A B W : IntMat} (d : ℕ)
    (h : ∀ i j, 3 ^ d * (A i j - B i j) = 2 ^ k i * W i j) : MatEq k A B := by
  intro i j
  have h3 : IsCoprime ((2 : ℤ) ^ k i) ((3 : ℤ) ^ d) := by
    have hodd : Odd ((3 : ℤ) ^ d) := (show Odd (3 : ℤ) by exact ⟨1, by norm_num⟩).pow
    exact hodd.isCoprime_two.symm.pow_left
  have hdvd : (2 : ℤ) ^ k i ∣ A i j - B i j := by
    refine Int.dvd_of_dvd_mul_right_of_gcd_one ⟨W i j, h i j⟩ ?_
    exact Int.isCoprime_iff_gcd_eq_one.mp h3
  rw [Int.modEq_iff_dvd]
  simpa only [neg_sub] using dvd_neg.mpr hdvd

end CFSG.CGT.Stroth77
