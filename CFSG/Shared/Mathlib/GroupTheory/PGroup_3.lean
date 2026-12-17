module

public import CFSG.Quasithin.EmptyFaithful.A38c5FmDefs
public import Mathlib.GroupTheory.PGroup

namespace CFSG.Quasithin.A38c5.Fm

public theorem rank_pgroup_cube {N : Subgroup P8} (hN : IsPGroup 2 ↥N) {y : P8} (hy : y ∈ N)
    (h3 : y ^ 3 = 1) : y = 1 := by
  obtain ⟨k, hk⟩ := hN ⟨y, hy⟩
  have hk' : y ^ 2 ^ k = 1 := by
    have := congrArg Subtype.val hk
    simpa [Subgroup.coe_pow] using this
  have h1 : orderOf y ∣ 2 ^ k := orderOf_dvd_of_pow_eq_one hk'
  have h2 : orderOf y ∣ 3 := orderOf_dvd_of_pow_eq_one h3
  have hcop : Nat.Coprime (2 ^ k) 3 := Nat.Coprime.pow_left k (by norm_num)
  have h4 : orderOf y ∣ Nat.gcd (2 ^ k) 3 := Nat.dvd_gcd h1 h2
  rw [hcop.gcd_eq_one] at h4
  exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp h4)

end CFSG.Quasithin.A38c5.Fm
