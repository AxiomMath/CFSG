module

public import Mathlib.GroupTheory.NoncommCoprod
public import Mathlib.GroupTheory.Sylow

import Mathlib.RingTheory.Coprime.Lemmas
import CFSG.Mathlib.Algebra.Group.Subgroup.Finite
import CFSG.Mathlib.GroupTheory.Subgroup.Simple
import CFSG.Mathlib.GroupTheory.Sylow
import CFSG.Shared.Mathlib.GroupTheory.Index_4

public section

namespace GL83.I243.Inner

variable {G : Type*} [Group G]

theorem le_sup_of_card_le [Finite G] {p : ℕ} (hp : 0 < p) {T B C : Subgroup G}
    (hTC : ∀ t ∈ T, ∀ c ∈ C, t * c = c * t) (hBC : ∀ b ∈ B, ∀ c ∈ C, b * c = c * b)
    (hBle : B ≤ T ⊔ C) (hT : Nat.card T ≤ p ^ 3) (hB : p ^ 3 ≤ Nat.card B)
    (hTinf : p ≤ Nat.card ↥(T ⊓ C)) (hBinf : Nat.card ↥(B ⊓ C) ≤ p) : T ≤ B ⊔ C := by
  have h1 := CFSG.card_sup_mul_card_inf_of_comm hBC
  have h2 := CFSG.card_sup_mul_card_inf_of_comm hTC
  have hcard : Nat.card ↥(T ⊔ C) ≤ Nat.card ↥(B ⊔ C) := by
    refine Nat.le_of_mul_le_mul_right ?_ hp
    calc Nat.card ↥(T ⊔ C) * p ≤ Nat.card ↥(T ⊔ C) * Nat.card ↥(T ⊓ C) :=
          Nat.mul_le_mul_left _ hTinf
      _ = Nat.card T * Nat.card C := h2
      _ ≤ p ^ 3 * Nat.card C := Nat.mul_le_mul_right _ hT
      _ ≤ Nat.card B * Nat.card C := Nat.mul_le_mul_right _ hB
      _ = Nat.card ↥(B ⊔ C) * Nat.card ↥(B ⊓ C) := h1.symm
      _ ≤ Nat.card ↥(B ⊔ C) * p := Nat.mul_le_mul_left _ hBinf
  exact le_sup_left.trans (Subgroup.eq_of_le_of_card_ge (sup_le hBle le_sup_right) hcard).ge

theorem exists_zpow_mul_zpow (x : G) {m n : ℕ} (h : Nat.Coprime m n) :
    ∃ a b : ℤ, x = (x ^ m) ^ a * (x ^ n) ^ b := by
  obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.mpr h
  refine ⟨a, b, ?_⟩
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add]
  have : (m : ℤ) * a + (n : ℤ) * b = 1 := by linarith
  rw [this, zpow_one]

theorem exists_pow_mem_of_sylow_map [Finite G] {p : ℕ} [Fact p.Prime] {K T : Subgroup G}
    (P : Sylow p K) (hP : (P : Subgroup K).map K.subtype = T) {k : G} (hk : k ∈ K)
    (hnorm : ∀ y ∈ K, y ∈ T ↔ k * y * k⁻¹ ∈ T) :
    ∃ n : ℕ, ¬ p ∣ n ∧ k ^ n ∈ T := by
  have hmem : ∀ h : K, h ∈ (P : Subgroup K) ↔ (h : G) ∈ T := by
    intro h
    rw [← hP]
    exact (Subgroup.mem_map_iff_mem K.subtype_injective).symm
  have hg : (⟨k, hk⟩ : K) ∈ Subgroup.normalizer ((P : Subgroup K) : Set K) := by
    rw [Subgroup.mem_normalizer_iff]
    intro h
    rw [hmem, hmem]
    exact hnorm h h.2
  obtain ⟨n, hn, hpow⟩ := CFSG.exists_pow_mem_of_mem_normalizer P hg
  refine ⟨n, hn, ?_⟩
  have := (hmem _).mp hpow
  simpa using this

theorem card_le_of_sylow_map [Finite G] {p : ℕ} [Fact p.Prime] {K T : Subgroup G}
    (P : Sylow p K) (hP : (P : Subgroup K).map K.subtype = T) (hK4 : ¬ p ^ 4 ∣ Nat.card K) :
    Nat.card T ≤ p ^ 3 := by
  have hp := (Fact.out : p.Prime)
  rw [← hP, Subgroup.card_map_of_injective K.subtype_injective, Sylow.card_eq_multiplicity]
  have hK0 : Nat.card K ≠ 0 := Nat.card_pos.ne'
  have h3 : (Nat.card K).factorization p ≤ 3 := by
    by_contra h
    push Not at h
    exact hK4 ((hp.pow_dvd_iff_le_factorization hK0).mpr h)
  exact Nat.pow_le_pow_right hp.pos h3

end GL83.I243.Inner
