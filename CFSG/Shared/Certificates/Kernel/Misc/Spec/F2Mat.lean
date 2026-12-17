module

public import CFSG.Certificates.Kernel.Misc.Spec.F2Mat
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Tactic.NormNum.Ineq

namespace CFSG.KD.E27Orth

open CFSG.KC.Misc.Spec (pkMat pkMat_mulF2) in
public theorem pkMat_inj {n a b : ℕ} (ha : a < 2 ^ (n * n)) (hb : b < 2 ^ (n * n))
    (h : pkMat n a = pkMat n b) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro k
  rcases Nat.lt_or_ge k (n * n) with hk | hk
  · have hn : 0 < n := by
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · subst h0
        simp at hk
      · exact h0
    have hi : k / n < n := by
      rw [Nat.div_lt_iff_lt_mul hn]
      exact hk
    have hj : k % n < n := Nat.mod_lt _ hn
    have e := congrFun (congrFun h ⟨k / n, hi⟩) ⟨k % n, hj⟩
    simp only [pkMat, Matrix.of_apply, Nat.div_add_mod] at e
    by_cases h1 : a.testBit k <;> by_cases h2 : b.testBit k <;> simp_all
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by norm_num) hk)),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by norm_num) hk))]

end CFSG.KD.E27Orth
