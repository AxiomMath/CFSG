module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.SetTheory.Cardinal.Finite
import CFSG.LieType.Ree.SuzukiFrobeniusExponents
import Mathlib.RingTheory.SimpleRing.Principal

namespace CFSG.RankThree.PartOne.SEITZ9
open CFSG.LieType.Ree
variable {a : ℕ} {K : Type} [Field K] [Finite K]

public theorem pow_theta_succ_injective (hK : Nat.card K = 2 ^ (2 * a + 1)) :
    Function.Injective fun x : K => x ^ (2 ^ (a + 1) + 1) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hbij, -, -⟩ := suzuki_frobenius_exponents a K hK
  have hne : 2 ^ (a + 1) + 1 ≠ 0 := Nat.succ_ne_zero _
  intro x y hxy
  simp only at hxy
  by_cases hx : x = 0
  · subst hx
    rw [zero_pow hne] at hxy
    exact (pow_eq_zero_iff hne |>.1 hxy.symm).symm
  · by_cases hy : y = 0
    · subst hy
      rw [zero_pow hne] at hxy
      exact (pow_eq_zero_iff hne |>.1 hxy)
    · have h : (Units.mk0 x hx) ^ (2 ^ (a + 1) + 1 : ℤ) =
          (Units.mk0 y hy) ^ (2 ^ (a + 1) + 1 : ℤ) := by
        apply Units.ext
        have e : (2 ^ (a + 1) + 1 : ℤ) = ((2 ^ (a + 1) + 1 : ℕ) : ℤ) := by push_cast; rfl
        rw [e, zpow_natCast, zpow_natCast, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
        exact hxy
      exact congrArg Units.val (hbij.1 h)

end CFSG.RankThree.PartOne.SEITZ9
