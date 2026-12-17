module

public import CFSG.RankThree.PartTwo.Sec21.FF79Vocab
import CFSG.Mathlib.Algebra.Star.SelfAdjoint
import CFSG.Mathlib.GroupTheory.Abelianization.Finite

namespace CFSG.RankThree.PartTwo.Sec21.FF79
open CFSG
open CFSG.RankThree.PartTwo.Sec21
open scoped Pointwise
variable {G : Type} [Group G]

public lemma mem_J_of_two_power {x : G} {X J' : Subgroup G} (hx : x ^ 3 = 1)
    (hXc : X ≤ Cen x) (hJc : J' ≤ Cen x) (hXodd : Odd (Nat.card X))
    (hXJ : ∀ u ∈ X, ∀ v ∈ J', u * v = v * u) {g : G}
    (hg : ∃ i : ℤ, ∃ u ∈ X, ∃ v ∈ J', g = x ^ i * u * v) {n : ℕ} (hn : g ^ (2 ^ n) = 1) :
    g ∈ J' := by
  obtain ⟨i, u, hu, v, hv, rfl⟩ := hg
  have hxu : Commute x u := (Subgroup.mem_centralizer_singleton_iff.mp (hXc hu)).symm
  have hxv : Commute x v := (Subgroup.mem_centralizer_singleton_iff.mp (hJc hv)).symm
  have huv : Commute u v := hXJ u hu v hv
  have hau : Commute (x ^ i) u := hxu.zpow_left i
  have hav : Commute (x ^ i * u) v := (hxv.zpow_left i).mul_left huv
  set m := 3 * Nat.card X with hm
  have hmodd : Odd m := (by decide : Odd 3).mul hXodd
  have hxm : (x ^ i) ^ m = 1 := by
    have : x ^ m = 1 := by rw [hm, pow_mul, hx, one_pow]
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, this, one_zpow]
  have hum : u ^ m = 1 := by
    have : u ^ Nat.card X = 1 := by
      have := pow_card_eq_one' (x := (⟨u, hu⟩ : X))
      exact congrArg Subtype.val this
    rw [hm, mul_comm, pow_mul, this, one_pow]
  have ham : (x ^ i * u) ^ m = 1 := by rw [hau.mul_pow, hxm, hum, one_mul]
  have h1 : (x ^ i * u) ^ (2 ^ n) ∈ J' := by
    have h2 : (x ^ i * u) ^ (2 ^ n) * v ^ (2 ^ n) = 1 := by rw [← hav.mul_pow]; exact hn
    have : (x ^ i * u) ^ (2 ^ n) = (v ^ (2 ^ n))⁻¹ := eq_inv_of_mul_eq_one_left h2
    rw [this]
    exact J'.inv_mem (J'.pow_mem hv _)
  exact J'.mul_mem (z_mem_of_two_pow_mem n _ m hmodd ham h1) hv

end CFSG.RankThree.PartTwo.Sec21.FF79

namespace CFSG.RankThree.PartTwo.Sec21.FF79
open CFSG
open CFSG.RankThree.PartTwo.Sec21
open scoped Pointwise
variable {G : Type} [Group G]

public lemma _root_.CFSG.RankThree.PartTwo.Sec21.FF79.z_sec4_facts [Finite G] {b : G} {J B : Subgroup G} {b₁ b₂ : G}
    (h4 : FF79Sec4 b J B b₁ b₂) :
    b ^ 3 = 1 ∧ b₁ ^ 3 = 1 ∧ b₂ ^ 3 = 1 ∧ b * b₁ = b₁ * b ∧ b * b₂ = b₂ * b ∧
      b₁ * b₂ = b₂ * b₁ ∧ b₁ ∉ Subgroup.zpowers b ∧ b₂ ∉ Subgroup.zpowers b := by
  obtain ⟨hEA, hBeq, -⟩ := h4.mono
  have hbB : b ∈ B := hBeq ▸ Subgroup.subset_closure (by simp)
  have hb₁B : b₁ ∈ B := hBeq ▸ Subgroup.subset_closure (by simp)
  have hb₂B : b₂ ∈ B := hBeq ▸ Subgroup.subset_closure (by simp)
  have : IsMulCommutative B := hEA.1.toIsMulCommutative
  have hcomm : ∀ u v : G, u ∈ B → v ∈ B → u * v = v * u := fun u v hu hv =>
    congrArg Subtype.val (hEA.1.is_comm.comm (⟨u, hu⟩ : B) ⟨v, hv⟩)
  have hcube : ∀ u : G, u ∈ B → u ^ 3 = 1 := by
    intro u hu
    obtain ⟨k, hk⟩ := hEA.1.exponent_dvd_p
    have : (⟨u, hu⟩ : B) ^ 3 = 1 := by
      rw [hk, pow_mul, Monoid.pow_exponent_eq_one, one_pow]
    exact congrArg Subtype.val this
  have h27 : Nat.card B = 27 := by rw [hEA.2]; norm_num
  have hb3 := hcube b hbB
  have hb₁3 := hcube b₁ hb₁B
  have hb₂3 := hcube b₂ hb₂B
  refine ⟨hb3, hb₁3, hb₂3, hcomm _ _ hbB hb₁B, hcomm _ _ hbB hb₂B, hcomm _ _ hb₁B hb₂B, ?_, ?_⟩
  · intro hz
    have := card_closure_le (x := b₂) hb3 hb₂3 (hcomm _ _ hbB hb₂B) hz
    have hs : ({b, b₂, b₁} : Set G) = {b, b₁, b₂} := by rw [Set.pair_comm b₂ b₁]
    rw [hs, ← hBeq, h27] at this
    omega
  · intro hz
    have := card_closure_le (x := b₁) hb3 hb₁3 (hcomm _ _ hbB hb₁B) hz
    rw [← hBeq, h27] at this
    omega

end CFSG.RankThree.PartTwo.Sec21.FF79
