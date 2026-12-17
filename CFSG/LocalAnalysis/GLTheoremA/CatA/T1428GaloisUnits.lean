module

public import CFSG.Open.LocalVocabulary

public section

namespace CFSG.LocalAnalysis.GLTheoremA

theorem two_pow_modEq_two_of_odd {f : ℕ} (hf : Odd f) : 2 ^ f ≡ 2 [MOD 3] := by
  obtain ⟨k, rfl⟩ := hf
  induction k with
  | zero => decide
  | succ k ih =>
      have hf' : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by ring
      rw [hf', pow_add, pow_two]
      have h4 : (4 : ℕ) ≡ 1 [MOD 3] := by decide
      calc 2 ^ (2 * k + 1) * 4 ≡ 2 * 1 [MOD 3] := Nat.ModEq.mul ih h4
           _ ≡ 2 [MOD 3] := by norm_num

end CFSG.LocalAnalysis.GLTheoremA
