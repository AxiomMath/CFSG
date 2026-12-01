module

public import Mathlib.NumberTheory.Padics.PadicVal.Basic

public section

namespace CFSG.AGLEmbeddingD2.McLaughlin.OrdinaryProofs

theorem u3two_padic_of_odd {n : ℕ} (h : Odd n) : padicValNat 2 n = 0 := by
  rw [Nat.padicValNat_def]
  apply multiplicity_eq_zero_of_not_dvd
  intro h2
  obtain ⟨m, rfl⟩ := h
  omega

theorem u3two_padic_cube_add_one (q : ℕ) (hq : Odd q) :
    padicValNat 2 (q ^ 3 + 1) = padicValNat 2 (q + 1) := by
  obtain ⟨k, rfl⟩ := hq
  have e : (2 * k + 1) ^ 3 + 1 = (2 * k + 1 + 1) * (4 * k ^ 2 + 2 * k + 1) := by ring
  have hodd : Odd (4 * k ^ 2 + 2 * k + 1) := ⟨2 * k ^ 2 + k, by ring⟩
  have hz : multiplicity 2 (4 * k ^ 2 + 2 * k + 1) = 0 := by
    rw [← Nat.padicValNat_def]
    exact u3two_padic_of_odd hodd
  rw [e, Nat.padicValNat_def,
    Nat.multiplicity_mul (p := 2) (a := 2 * k + 1 + 1) (b := 4 * k ^ 2 + 2 * k + 1)
      (by omega) (by positivity),
    hz, add_zero, Nat.padicValNat_def]

theorem u3two_padic_sq_sub_one (q : ℕ) (hq : Odd q) (h1 : 1 < q) :
    padicValNat 2 (q ^ 2 - 1) = padicValNat 2 (q - 1) + padicValNat 2 (q + 1) := by
  obtain ⟨k, rfl⟩ := hq
  have hk : 1 ≤ k := by omega
  have e1 : (2 * k + 1) ^ 2 - 1 = 2 * k * (2 * k + 1 + 1) := by
    have : (2 * k + 1) ^ 2 = 2 * k * (2 * k + 1 + 1) + 1 := by ring
    omega
  have e2 : 2 * k + 1 - 1 = 2 * k := by omega
  rw [e1, e2, Nat.padicValNat_def,
    Nat.multiplicity_mul (p := 2) (a := 2 * k) (b := 2 * k + 1 + 1) (by omega) (by omega)]
  simp only [Nat.padicValNat_def]

theorem u3two_padic_add_one_of_mod4_one (q : ℕ) (h : q % 4 = 1) :
    padicValNat 2 (q + 1) = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, q = 4 * m + 1 := ⟨q / 4, by omega⟩
  have e : 4 * m + 1 + 1 = 2 * (2 * m + 1) := by ring
  have hodd : Odd (2 * m + 1) := ⟨m, rfl⟩
  have hz : multiplicity 2 (2 * m + 1) = 0 := by
    rw [← Nat.padicValNat_def]
    exact u3two_padic_of_odd hodd
  rw [e, Nat.padicValNat_def,
    Nat.multiplicity_mul (p := 2) (a := 2) (b := 2 * m + 1) (by norm_num) (by omega),
    hz, add_zero, Nat.Prime.multiplicity_self]

theorem u3two_padic_sub_one_of_mod4_three (q : ℕ) (h : q % 4 = 3) :
    padicValNat 2 (q - 1) = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, q = 4 * m + 3 := ⟨q / 4, by omega⟩
  have e : 4 * m + 3 - 1 = 2 * (2 * m + 1) := by omega
  have hodd : Odd (2 * m + 1) := ⟨m, rfl⟩
  have hz : multiplicity 2 (2 * m + 1) = 0 := by
    rw [← Nat.padicValNat_def]
    exact u3two_padic_of_odd hodd
  rw [e, Nat.padicValNat_def,
    Nat.multiplicity_mul (p := 2) (a := 2) (b := 2 * m + 1) (by norm_num) (by omega),
    hz, add_zero, Nat.Prime.multiplicity_self]

theorem u3two_padic_order (q : ℕ) (hq : Odd q) (h1 : 1 < q) :
    padicValNat 2 (q ^ 3 * (q ^ 2 - 1) * (q ^ 3 + 1)) =
      padicValNat 2 (q - 1) + 2 * padicValNat 2 (q + 1) := by
  have hq2 : 1 < q ^ 2 := by nlinarith
  have hq3 : q ^ 3 ≠ 0 := pow_ne_zero 3 (by omega)
  have hsub : q ^ 2 - 1 ≠ 0 := by omega
  have hadd : q ^ 3 + 1 ≠ 0 := by omega
  have hodd3 : Odd (q ^ 3) := hq.pow
  have hmul : ∀ a b : ℕ, a ≠ 0 → b ≠ 0 →
      padicValNat 2 (a * b) = padicValNat 2 a + padicValNat 2 b := by
    intro a b ha hb
    simp only [Nat.padicValNat_def]
    exact Nat.multiplicity_mul ha hb
  rw [hmul (q ^ 3 * (q ^ 2 - 1)) (q ^ 3 + 1) (mul_ne_zero hq3 hsub) hadd,
    hmul (q ^ 3) (q ^ 2 - 1) hq3 hsub,
    u3two_padic_of_odd hodd3, u3two_padic_sq_sub_one q hq h1,
    u3two_padic_cube_add_one q hq]
  omega

end CFSG.AGLEmbeddingD2.McLaughlin.OrdinaryProofs

end
