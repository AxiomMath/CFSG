module

public import Mathlib.GroupTheory.PGroup
import CFSG.Shared.Mathlib.GroupTheory.PGroup

public section

namespace CFSG.Quasithin

namespace F112B3

variable {G : Type*} [Group G]

theorem four_dvd_sub_of_pow_modEq {c n : ℕ} (hc : c ≤ n) (h : 2 ^ n ≡ 2 ^ c [MOD 5]) :
    4 ∣ n - c := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hc
  have h1 : 2 ^ d ≡ 1 [MOD 5] := by
    have h2 : 2 ^ c * 2 ^ d ≡ 2 ^ c * 1 [MOD 5] := by
      rw [← pow_add, mul_one]; exact h
    exact Nat.ModEq.cancel_left_of_coprime (by
      rw [show Nat.gcd 5 (2 ^ c) = 1 from
        (Nat.Coprime.pow_right c (by decide : Nat.Coprime 5 2))]) h2
  rw [Nat.add_sub_cancel_left]
  have hd : 2 ^ d % 5 = 2 ^ (d % 4) % 5 := by
    conv_lhs => rw [← Nat.div_add_mod d 4, pow_add, pow_mul]
    rw [Nat.mul_mod, Nat.pow_mod]
    norm_num
  have h3 : 2 ^ d % 5 = 1 := h1
  have h4 : d % 4 < 4 := Nat.mod_lt _ (by norm_num)
  have h5 : d % 4 = 0 := by
    rw [hd] at h3
    interval_cases (d % 4) <;> simp_all
  omega

theorem sixteen_mul_card_le [Finite G] {S : Subgroup G} (hS2 : IsPGroup 2 S) {x : G}
    (hx : x ^ 5 = 1) (hxS : x ∈ Subgroup.normalizer (S : Set G))
    (hne : ¬ S ≤ Subgroup.centralizer {x}) :
    16 * Nat.card ↥(S ⊓ Subgroup.centralizer {x}) ≤ Nat.card S := by
  have hmod := card_modEq_card_inf_centralizer hx hxS
  obtain ⟨n, hn⟩ := (IsPGroup.iff_card (p := 2)).mp hS2
  obtain ⟨c, hc⟩ :=
    (IsPGroup.iff_card (p := 2)).mp (hS2.to_inf_left (K := Subgroup.centralizer {x}))
  have hcle : Nat.card ↥(S ⊓ Subgroup.centralizer {x}) ∣ Nat.card S :=
    Subgroup.card_dvd_of_le inf_le_left
  have hcn : c ≤ n := by
    rw [hn, hc] at hcle
    exact (Nat.pow_dvd_pow_iff_le_right (by norm_num)).mp hcle
  have hlt : c < n := by
    rcases hcn.lt_or_eq with h | h
    · exact h
    · exfalso
      apply hne
      have heq : S ⊓ Subgroup.centralizer {x} = S := by
        refine Subgroup.eq_of_le_of_card_ge (inf_le_left) ?_
        rw [hn, hc, h]
      exact heq ▸ inf_le_right
  rw [hn, hc] at hmod ⊢
  have h4 := four_dvd_sub_of_pow_modEq hcn hmod
  obtain ⟨m, hm⟩ := h4
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · rw [h0] at hm; omega
    · exact h0
  have : n = c + 4 * m := by omega
  rw [this, pow_add]
  have h16 : 16 ≤ 2 ^ (4 * m) := by
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ (4 * m) := Nat.pow_le_pow_right (by norm_num) (by omega)
  calc 16 * 2 ^ c = 2 ^ c * 16 := by ring
    _ ≤ 2 ^ c * 2 ^ (4 * m) := Nat.mul_le_mul_left _ h16

end F112B3

end CFSG.Quasithin
