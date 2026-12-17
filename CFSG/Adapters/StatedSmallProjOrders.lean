module

public import CFSG.Timmesfeld.Orders.ClassicalUnitaryThree

public section

namespace CFSG.Open.StatedAPI

open CFSG.Assembly.LowTwoRank

theorem card_statedProj_statedSU_three_of_prime {K : Type} [Field K] {p : ℕ} (hp : p.Prime)
    (hK : Nat.card K = p ^ 2) :
    Nat.card (StatedProj (StatedSU 3 p K)) =
      p ^ 3 * ((p ^ 2 - 1) * (p ^ 3 + 1)) / Nat.gcd 3 (p + 1) := by
  have hK' : Nat.card K = (p ^ 1) ^ 2 := by rw [hK, pow_one]
  have h := CFSG.Timmesfeld.ClassicalOrders.card_statedProj_statedSU hp (le_refl 1) hK'
    (by norm_num : 2 ≤ 3)
  simp only [pow_one] at h
  rw [h, show Finset.Icc 2 3 = {2, 3} by decide, Finset.prod_pair (by norm_num)]
  have hq : 1 ≤ p := hp.one_lt.le
  have h2 : (((p : ℕ) : ℤ) ^ 2 - (-1) ^ 2).toNat = p ^ 2 - 1 := by
    have : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ (by omega)
    rw [show ((p : ℕ) : ℤ) ^ 2 - (-1) ^ 2 = ((p ^ 2 - 1 : ℕ) : ℤ) by
      push_cast [Nat.cast_sub this]; ring]
    exact Int.toNat_natCast _
  have h3 : (((p : ℕ) : ℤ) ^ 3 - (-1) ^ 3).toNat = p ^ 3 + 1 := by
    rw [show ((p : ℕ) : ℤ) ^ 3 - (-1) ^ 3 = ((p ^ 3 + 1 : ℕ) : ℤ) by push_cast; ring]
    exact Int.toNat_natCast _
  rw [h2, h3]

end CFSG.Open.StatedAPI
