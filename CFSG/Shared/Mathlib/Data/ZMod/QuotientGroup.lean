module

public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.Tactic.NormNum.Prime

namespace CFSG.Quasithin.H13.S126Y
variable {Y : Type*} [Group Y]

public theorem zpowers_eq_of_mem [Finite Y] {z c : Y} (hz5 : orderOf z = 5) (hc : c ∈ Subgroup.zpowers z)
    (hc1 : c ≠ 1) : Subgroup.zpowers c = Subgroup.zpowers z := by
  have hc5 : c ^ 5 = 1 := by
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hc
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ← hz5, pow_orderOf_eq_one,
      one_zpow]
  have hco : orderOf c = 5 := by
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 5)).mp (orderOf_dvd_of_pow_eq_one hc5) with
      h | h
    · exact absurd (orderOf_eq_one_iff.mp h) hc1
    · exact h
  refine Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hc) ?_
  rw [Nat.card_zpowers, Nat.card_zpowers, hz5, hco]

end CFSG.Quasithin.H13.S126Y

namespace CFSG.KS.HNClsL
variable {G : Type*} [Group G]

public theorem zpowers_eq_of_mem [Finite G] {a b : G} (h : a ∈ Subgroup.zpowers b)
    (ho : orderOf a = orderOf b) : Subgroup.zpowers a = Subgroup.zpowers b := by
  refine Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.2 h) ?_
  rw [Nat.card_zpowers, Nat.card_zpowers, ho]

end CFSG.KS.HNClsL
