module

public import Mathlib.GroupTheory.PGroup
import Mathlib.Order.CompletePartialOrder

namespace CFSG.RankThree.PartTwo.KFacts
open scoped Pointwise
variable {G : Type*} [Group G] [Finite G]

omit [Finite G] in
public theorem inf_eq_bot_of_coprime {p : ℕ} [Fact p.Prime] {A T : Subgroup G} (hA : IsPGroup p A)
    (hT : ¬ p ∣ Nat.card T) : A ⊓ T = ⊥ := by
  rw [eq_bot_iff]
  intro y hy
  rw [Subgroup.mem_bot]
  obtain ⟨k, hk⟩ := hA ⟨y, hy.1⟩
  have hk' : y ^ p ^ k = 1 := by simpa using congrArg Subtype.val hk
  have h1 : orderOf y ∣ p ^ k := orderOf_dvd_of_pow_eq_one hk'
  have h2 : orderOf y ∣ Nat.card T := Subgroup.orderOf_dvd_natCard T hy.2
  have hcop : Nat.Coprime (p ^ k) (Nat.card T) :=
    Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd Fact.out).mpr hT)
  have h3 : orderOf y = 1 := Nat.eq_one_of_dvd_coprimes hcop h1 h2
  exact orderOf_eq_one_iff.mp h3

end CFSG.RankThree.PartTwo.KFacts

namespace CFSG.AGLEmbedding
variable {G : Type} [Group G]

public theorem isPGroup_zpowers_of_pow_eq_one {q k : ℕ} {x : G} (hx : x ^ q ^ k = 1) :
    IsPGroup q (Subgroup.zpowers x) := by
  rintro ⟨z, hz⟩
  obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
  refine ⟨k, Subtype.ext ?_⟩
  simp only [SubgroupClass.coe_pow, OneMemClass.coe_one]
  rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hx, one_zpow]

end CFSG.AGLEmbedding
