module

public import Mathlib.GroupTheory.PGroup

public section

namespace CFSG.GH74.Uniqueness

open Subgroup

variable {G : Type*} [Group G]

@[expose] def primaryComponent (B : Subgroup G) (hB : ∀ a ∈ B, ∀ b ∈ B, a * b = b * a) (p : ℕ) :
    Subgroup G where
  carrier := {x | x ∈ B ∧ ∃ k : ℕ, x ^ (p ^ k) = 1}
  one_mem' := ⟨B.one_mem, 0, one_pow _⟩
  mul_mem' := by
    rintro a b ⟨haB, i, hai⟩ ⟨hbB, j, hbj⟩
    refine ⟨B.mul_mem haB hbB, i + j, ?_⟩
    have hc : Commute a b := hB a haB b hbB
    rw [hc.mul_pow, pow_add, pow_mul, hai, one_pow, mul_comm (p ^ i) (p ^ j), pow_mul, hbj,
      one_pow, one_mul]
  inv_mem' := by
    rintro a ⟨haB, i, hai⟩
    exact ⟨B.inv_mem haB, i, by rw [inv_pow, hai, inv_one]⟩

theorem mem_primaryComponent {B : Subgroup G} {hB : ∀ a ∈ B, ∀ b ∈ B, a * b = b * a} {p : ℕ}
    {x : G} : x ∈ primaryComponent B hB p ↔ x ∈ B ∧ ∃ k : ℕ, x ^ (p ^ k) = 1 := Iff.rfl

theorem primaryComponent_le {B : Subgroup G} {hB : ∀ a ∈ B, ∀ b ∈ B, a * b = b * a} {p : ℕ} :
    primaryComponent B hB p ≤ B := fun _ hx => hx.1

theorem primaryComponent_conj {B : Subgroup G} {hB : ∀ a ∈ B, ∀ b ∈ B, a * b = b * a} {p : ℕ}
    {g a : G} (hg : ∀ b ∈ B, g * b * g⁻¹ ∈ B) (ha : a ∈ primaryComponent B hB p) :
    g * a * g⁻¹ ∈ primaryComponent B hB p := by
  obtain ⟨haB, i, hai⟩ := ha
  refine ⟨hg a haB, i, ?_⟩
  rw [conj_pow, hai]
  group

theorem isPGroup_primaryComponent {B : Subgroup G} {hB : ∀ a ∈ B, ∀ b ∈ B, a * b = b * a} {p : ℕ}
    (hp : p.Prime) : IsPGroup p (primaryComponent B hB p) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [IsPGroup.iff_orderOf]
  rintro ⟨x, hx⟩
  obtain ⟨-, k, hk⟩ := id hx
  have h1 : orderOf x ∣ p ^ k := orderOf_dvd_of_pow_eq_one hk
  obtain ⟨m, -, hm⟩ := (Nat.dvd_prime_pow hp).mp h1
  exact ⟨m, by rw [Subgroup.orderOf_mk]; exact hm⟩

theorem mem_primaryComponent_of_orderOf {B : Subgroup G} {hB : ∀ a ∈ B, ∀ b ∈ B, a * b = b * a}
    {p : ℕ} {x : G} (hx : x ∈ B) {m : ℕ} (hm : orderOf x = p ^ m) :
    x ∈ primaryComponent B hB p :=
  ⟨hx, m, by rw [← hm]; exact pow_orderOf_eq_one x⟩

end CFSG.GH74.Uniqueness

end

namespace CFSG.GH74.GLS.Th2.L84Syl
open Subgroup
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

public theorem exists_involution_mem_center {R : Subgroup G} (hR : IsPGroup 2 ↥R) {x : G} (hxR : x ∈ R)
    (hx1 : x ≠ 1) : ∃ u ∈ R, orderOf u = 2 ∧ ∀ r ∈ R, u * r = r * u := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Nontrivial ↥R := ⟨⟨⟨x, hxR⟩, 1, fun h => hx1 (congrArg Subtype.val h)⟩⟩
  have := hR.center_nontrivial
  have hC : IsPGroup 2 ↥(center ↥R) := hR.of_injective (center ↥R).subtype (center ↥R).subtype_injective
  obtain ⟨n, hn⟩ := hC.exists_card_eq
  have hn0 : n ≠ 0 := by
    rintro rfl
    have h1 : 1 < Nat.card ↥(center ↥R) := Finite.one_lt_card
    rw [hn] at h1
    simp at h1
  have hdvd : 2 ∣ Nat.card ↥(center ↥R) := by rw [hn]; exact dvd_pow_self 2 hn0
  obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' 2 hdvd
  refine ⟨((a : ↥R) : G), (a : ↥R).2, ?_, fun r hr => ?_⟩
  · rw [Subgroup.orderOf_coe, Subgroup.orderOf_coe]
    exact ha
  · have := Subgroup.mem_center_iff.1 a.2 ⟨r, hr⟩
    exact (congrArg Subtype.val this).symm

end CFSG.GH74.GLS.Th2.L84Syl

namespace CFSG.LocalAnalysis.GLTheoremA.CatB.I1431YU4

public theorem pow_three_of_mem_center {Q : Type} [Group Q] (hZ : IsPGroup 3 (Subgroup.center Q))
    {a : Q} (ha : a ∈ Subgroup.center Q) : ∃ k : ℕ, a ^ (3 ^ k) = 1 := by
  obtain ⟨k, hk⟩ := hZ ⟨a, ha⟩
  exact ⟨k, by simpa using congrArg Subtype.val hk⟩

end CFSG.LocalAnalysis.GLTheoremA.CatB.I1431YU4
