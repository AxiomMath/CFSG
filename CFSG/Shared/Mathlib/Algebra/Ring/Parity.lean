module

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Nat.Choose.Basic

namespace CFSG.Timmesfeld.Orders

public theorem odd_two_pow_sub_one {a : ℕ} (ha : 0 < a) : Odd (2 ^ a - 1) :=
  Nat.Even.sub_odd Nat.one_le_two_pow ((Nat.even_pow' ha.ne').mpr even_two) odd_one

end CFSG.Timmesfeld.Orders

namespace CFSG.HardMathSupport.Meierfrankenfeld.PSUScalar

public theorem two_mul_choose_two (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  rw [Nat.choose_two_right]
  exact Nat.mul_div_cancel' (Nat.two_dvd_mul_sub_one n)

end CFSG.HardMathSupport.Meierfrankenfeld.PSUScalar

namespace CFSG
variable {A : Type*} [Group A]

public theorem pow_odd_of_mul_self_eq_one {y : A} (hy : y * y = 1) {m : ℕ} (hm : Odd m) : y ^ m = y := by
  obtain ⟨k, rfl⟩ := hm
  rw [pow_succ, pow_mul, sq, hy, one_pow, one_mul]

end CFSG

namespace CFSG.CGT.PushingUpLit.CGT6
variable {V : Type*} [CommGroup V]

public theorem pow_odd_eq_self (hV : ∀ v : V, v ^ 2 = 1) (c : V) {k : ℕ} (hk : Odd k) : c ^ k = c := by
  obtain ⟨m, rfl⟩ := hk
  rw [pow_succ, pow_mul, hV c, one_pow, one_mul]

end CFSG.CGT.PushingUpLit.CGT6
