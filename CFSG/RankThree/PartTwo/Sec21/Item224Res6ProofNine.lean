module

public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.ZMod.QuotientGroup
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.IntervalCases

public section

namespace CFSG.RankThree.PartTwo.Sec21.Item224Res6Proof

theorem not_mem_zpowers_mul {G : Type*} [Group G] {a b : G} (hab : a * b = b * a)
    (ha3 : orderOf a = 3) (hb3 : b ^ 3 = 1) (hba : b ∉ Subgroup.zpowers a) :
    a ∉ Subgroup.zpowers (a * b) := by
  intro hmem
  obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.mp hmem
  have hcomm : Commute a b := hab
  rw [hcomm.mul_zpow] at hi
  have hbi : b ^ i = a ^ (1 - i) := by
    rw [zpow_sub, zpow_one]
    calc b ^ i = (a ^ i)⁻¹ * (a ^ i * b ^ i) := by group
      _ = (a ^ i)⁻¹ * a := by rw [hi]
      _ = a * (a ^ i)⁻¹ := ((Commute.zpow_left (Commute.refl a) i).inv_left).eq
  have hb1 : b ≠ 1 := fun h1 => hba (h1 ▸ one_mem _)
  have hbord : orderOf b = 3 := orderOf_eq_prime hb3 hb1
  by_cases hbi1 : b ^ i = 1
  · have h1 : ((orderOf b : ℕ) : ℤ) ∣ i := orderOf_dvd_iff_zpow_eq_one.mpr hbi1
    have h2 : a ^ (1 - i) = 1 := hbi ▸ hbi1
    have h3 : ((orderOf a : ℕ) : ℤ) ∣ 1 - i := orderOf_dvd_iff_zpow_eq_one.mpr h2
    rw [hbord] at h1
    rw [ha3] at h3
    have h4 := dvd_add h1 h3
    rw [add_sub_cancel] at h4
    norm_num at h4
  · apply hba
    have hbi3' : (b ^ i) ^ 3 = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hb3, one_zpow]
    have hbi3 : orderOf (b ^ i) = 3 := orderOf_eq_prime hbi3' hbi1
    have hfin : Finite (Subgroup.zpowers b) :=
      Nat.finite_of_card_ne_zero (by rw [Nat.card_zpowers, hbord]; norm_num)
    have hle : Subgroup.zpowers (b ^ i) ≤ Subgroup.zpowers b :=
      Subgroup.zpowers_le.mpr (Subgroup.zpow_mem_zpowers b i)
    have heq : Subgroup.zpowers (b ^ i) = Subgroup.zpowers b :=
      Subgroup.eq_of_le_of_card_ge hle (by rw [Nat.card_zpowers, Nat.card_zpowers, hbi3, hbord])
    have hbmem : b ∈ Subgroup.zpowers (b ^ i) := heq ▸ Subgroup.mem_zpowers b
    have hle' : Subgroup.zpowers (b ^ i) ≤ Subgroup.zpowers a :=
      Subgroup.zpowers_le.mpr (hbi ▸ Subgroup.zpow_mem_zpowers a (1 - i))
    exact hle' hbmem

end CFSG.RankThree.PartTwo.Sec21.Item224Res6Proof
