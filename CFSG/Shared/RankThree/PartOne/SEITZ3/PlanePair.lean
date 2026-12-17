module

public import Mathlib.GroupTheory.OrderOfElement
import CFSG.Mathlib.Algebra.Group.Subgroup.Finite
import CFSG.RankThree.PartOne.SEITZ3.PlanePair

namespace CFSG.RankThree.PartOne.SEITZ12
open CFSG
open CFSG.RankThree.PartOne.SEITZ3
variable {G : Type*} [Group G]

public theorem phi4c_plane_of_commuting [Finite G] {p : ℕ} [Fact p.Prime] {a b : G}
    (ha : orderOf a = p) (hb : orderOf b = p) (hab : a * b = b * a)
    (hinf : Subgroup.zpowers a ⊓ Subgroup.zpowers b = ⊥) :
    (∀ x ∈ Subgroup.zpowers a ⊔ Subgroup.zpowers b, x ^ p = 1) ∧
      Nat.card ↥(Subgroup.zpowers a ⊔ Subgroup.zpowers b) = p ^ 2 := by
  have hcomm : ∀ x ∈ Subgroup.zpowers a, ∀ y ∈ Subgroup.zpowers b, x * y = y * x := by
    intro x hx y hy
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
    exact ((show Commute a b from hab).zpow_zpow m n).eq
  have hap : a ^ p = 1 := by rw [← ha]; exact pow_orderOf_eq_one a
  have hbp : b ^ p = 1 := by rw [← hb]; exact pow_orderOf_eq_one b
  have hzp : ∀ {c : G}, c ^ p = 1 → ∀ y ∈ Subgroup.zpowers c, y ^ p = 1 := by
    intro c hc y hy
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hc, one_zpow]
  refine ⟨fun x hx => ?_, ?_⟩
  · rw [← pairHom_range _ _ hcomm] at hx
    obtain ⟨⟨a', b'⟩, rfl⟩ := hx
    rw [pairHom_apply]
    have hc' : Commute (a' : G) (b' : G) := hcomm a' a'.2 b' b'.2
    rw [hc'.mul_pow, hzp hap a' a'.2, hzp hbp b' b'.2, one_mul]
  · rw [kd291_card_sup_of_commute hinf hcomm, Nat.card_zpowers, Nat.card_zpowers, ha, hb, sq]

end CFSG.RankThree.PartOne.SEITZ12
