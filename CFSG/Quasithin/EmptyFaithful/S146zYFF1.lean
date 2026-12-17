module

public import CFSG.Quasithin.Vol2.F134LieF4Group

public section

namespace CFSG.Quasithin.S146zY.TwoF4

open CFSG.ABGLocalTools CFSG.LieType.BorelTits CFSG.Quasithin.F134.LieF4

theorem not_dvd_twentyFive_mul_pow_twelve {n : ℕ} (hn : 3 ≤ n) :
    ¬ 25 * (2 ^ n) ^ 12 ∣ Nat.factorial 25 := by
  intro h
  have h36 : 2 ^ 36 ∣ 25 * (2 ^ n) ^ 12 := by
    refine Dvd.dvd.mul_left ?_ 25
    rw [← pow_mul]
    exact pow_dvd_pow 2 (by omega)
  exact (by decide : ¬ 2 ^ 36 ∣ Nat.factorial 25) (h36.trans h)

end CFSG.Quasithin.S146zY.TwoF4
