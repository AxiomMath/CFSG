module

public import CFSG.LocalAnalysis.OddStandard.SmallF3.FritzII.FzY4Defs
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.NormNum.NatFactorial

namespace CFSG.OddStandard.SmallF3.FritzII

public theorem card_FzZ2xSigma4 : Nat.card FzZ2xSigma4 = 48 := by
  rw [Nat.card_prod]
  norm_num [Nat.card_eq_fintype_card, Fintype.card_perm, Nat.factorial, ZMod.card]

end CFSG.OddStandard.SmallF3.FritzII

namespace CFSG.OddStandard.SmallF3.FritzII

public theorem three_dvd_orderOf_of_pow_twelve (z : FzZ2xSigma4) (h12 : z ^ 12 = 1)
    (h4 : z ^ 4 ≠ 1) : 3 ∣ orderOf z := by
  have hdvd : orderOf z ∣ 12 := orderOf_dvd_iff_pow_eq_one.mpr h12
  by_contra h3
  have hcop : Nat.Coprime (orderOf z) 3 :=
    ((Nat.prime_three.coprime_iff_not_dvd).mpr h3).symm
  have hdvd4 : orderOf z ∣ 4 := hcop.dvd_of_dvd_mul_right (m := 4) hdvd
  exact h4 (orderOf_dvd_iff_pow_eq_one.mp hdvd4)

end CFSG.OddStandard.SmallF3.FritzII

namespace CFSG.OddStandard.SmallF3.FritzII

public theorem FzZ2xSigma4_pow_twelve (z : FzZ2xSigma4) : z ^ 12 = 1 := by
  have h : ∀ z : FzZ2xSigma4, z ^ 12 = 1 := by decide +kernel
  exact h z

end CFSG.OddStandard.SmallF3.FritzII
