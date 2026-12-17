module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.NormNum.GCD

namespace CFSG

public theorem eq_one_of_pow_three_of_pow_two {G : Type*} [Group G] {g : G} (h3 : g ^ 3 = 1)
    {m : ℕ} (h2 : g ^ 2 ^ m = 1) : g = 1 := by
  have hcop : Nat.Coprime 3 (2 ^ m) := Nat.Coprime.pow_right m (by norm_num)
  exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes hcop (orderOf_dvd_of_pow_eq_one h3)
    (orderOf_dvd_of_pow_eq_one h2))

end CFSG

namespace CFSG.Quasithin.H13.Ch4.L4316

public theorem units_pow_three {K : Type*} [Field K] [Finite K] (hK : Nat.card K = 4) (x : Kˣ) :
    x ^ 3 = 1 := by
  have : Fintype K := Fintype.ofFinite K
  classical
  have h3 : Fintype.card Kˣ = 3 := by
    rw [Fintype.card_units, ← Nat.card_eq_fintype_card, hK]
  rw [← h3]
  exact pow_card_eq_one

end CFSG.Quasithin.H13.Ch4.L4316
