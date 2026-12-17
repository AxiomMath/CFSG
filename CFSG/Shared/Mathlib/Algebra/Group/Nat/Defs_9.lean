module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.SetTheory.Cardinal.Finite
import CFSG.Mathlib.Algebra.Group.Nat.Defs

namespace CFSG.KC.Misc.Oq

public theorem two_pow_add_eq_xor' {k w : ℕ} (hw : w < 2 ^ k) : w ^^^ 2 ^ k = 2 ^ k + w := by
  rw [two_pow_add_xor hw, Nat.xor_comm]

end CFSG.KC.Misc.Oq

namespace CFSG.Quasithin.H13.KGSz
variable {a : ℕ} {K : Type} [Field K]

public theorem exists_zpow_eq [Finite K] (hK : Nat.card K = 2 ^ (2 * a + 1)) (c : Kˣ) :
    ∃ l : Kˣ, l ^ (-1 - (2 ^ a : ℤ)) = c := by
  classical
  have := Fintype.ofFinite K
  have hcop : (Nat.card Kˣ).Coprime (2 ^ a + 1) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units, ← Nat.card_eq_fintype_card, hK]
    exact coprime_two_pow a
  obtain ⟨l, hl⟩ := (Nat.Coprime.pow_left_bijective hcop).2 c⁻¹
  refine ⟨l, ?_⟩
  rw [show (-1 - (2 ^ a : ℤ)) = -((2 ^ a + 1 : ℕ) : ℤ) by push_cast; ring, _root_.zpow_neg,
    zpow_natCast]
  have hl' : l ^ (2 ^ a + 1) = c⁻¹ := hl
  rw [hl', inv_inv]

end CFSG.Quasithin.H13.KGSz

namespace CFSG.ComponentClassification.CatFC.DS81.ClArith

public theorem eightynine_dvd_two_pow_sub_one_iff (m : ℕ) : 89 ∣ 2 ^ m - 1 ↔ 11 ∣ m := by
  rw [dvd_two_pow_sub_one_iff_mod, two_pow_mod_of_two_pow_eleven (by norm_num) m,
    Nat.dvd_iff_mod_eq_zero]
  have h := Nat.mod_lt m (by norm_num : 0 < 11)
  generalize m % 11 = r at h ⊢
  interval_cases r <;> decide

end CFSG.ComponentClassification.CatFC.DS81.ClArith

namespace CFSG.LocalAnalysis.GLTheoremA.CatDistinct

public theorem odd_pow_two_pow_add_one {a j : ℕ} (ha : 1 ≤ a) (hj : 1 ≤ j) : Odd ((2 ^ a) ^ j + 1) := by
  rw [← pow_mul]
  exact Quasithin.A318Excl.odd_two_pow_add_one' (by nlinarith)

end CFSG.LocalAnalysis.GLTheoremA.CatDistinct
